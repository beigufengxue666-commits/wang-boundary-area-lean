import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-! 读取本项目生成的常量，只导入项目以外的依赖，将全部定理和所需的本地声明送回 Lean 内核。
在项目根目录运行 lake env lean --run ReplayRigidity.lean。 -/
open Lean

private def theoremEntry : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut project := #[`BoundaryArea]
  for entry in ← System.FilePath.readDir "BoundaryArea" do
    if entry.path.extension == some "lean" then
      project := project.push (.str `BoundaryArea (entry.path.fileStem.getD ""))
  project := project.push `Seven
  for entry in ← System.FilePath.readDir "Seven" do
    if entry.path.extension == some "lean" then
      project := project.push (.str `Seven (entry.path.fileStem.getD ""))
  project := project ++ #[`SmoothRigidity, `RiemannianArea]
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for mod in project do
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      if (`BoundaryArea).isPrefixOf i.module || (`Seven).isPrefixOf i.module ||
          i.module == `SmoothRigidity || i.module == `RiemannianArea then
        unless project.contains i.module do throw <| IO.userError s!"Unlisted module {i.module}"
      else if !deps.any (fun j => j.module == i.module) then
        deps := deps.push { module := i.module }
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if theoremEntry ci then throw <| IO.userError s!"Ineligible theorem {ci.name}"
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
      if theoremEntry ci then theorems := theorems + 1
      if let some old := cs[ci.name]? then
        unless old.type == ci.type do throw <| IO.userError s!"Duplicate mismatch {ci.name}"
      cs := cs.insert ci.name ci
  IO.println s!"Reading {deps.size} external imports for {project.size} local modules"
  let base ← importModules deps {}
  for n in [`BoundaryArea.Explicit.boundary_area,
      `BoundaryArea.SmoothRigidity.wall_disk,
      `BoundaryArea.SmoothRigidity.centered,
      `BoundaryArea.SmoothRigidity.rigid_family,
      `BoundaryArea.SmoothRigidity.spoke_dist,
      `BoundaryArea.SmoothRigidity.representation,
      `BoundaryArea.SmoothRigidity.smooth_forward,
      `BoundaryArea.SmoothRigidity.smooth_backward,
      `BoundaryArea.SmoothRigidity.pullback,
      `BoundaryArea.SmoothRigidity.maps_interior,
      `BoundaryArea.SmoothRigidity.inside,
      `BoundaryArea.SmoothRigidity.length_image,
      `BoundaryArea.SmoothRigidity.lift_segment,
      `BoundaryArea.SmoothRigidity.isometry_of_pullback,
      `BoundaryArea.SmoothRigidity.pure_iff,
      `BoundaryArea.SmoothRigidity.round_iff,
      `BoundaryArea.RiemannianArea.boundary_area,
      `BoundaryArea.RiemannianArea.riemannian_boundary_area] do
    if base.contains n || !cs.contains n then throw <| IO.userError s!"Missing fresh theorem {n}"
  -- Do not merge unrelated private parser extensions from distinct modules.
  let mut todo : Array Name := #[]
  for (n, ci) in cs do
    if theoremEntry ci then todo := todo.push n
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if fresh.contains n then continue
    if let some ci := cs[n]? then
      fresh := fresh.insert n ci
      for d in ci.getUsedConstantsAsSet do
        if cs.contains d then todo := todo.push d
      if let .inductInfo info := ci then
        for d in info.all do todo := todo.push d
      if let .ctorInfo info := ci then
        todo := todo.push info.induct
  for (n, ci) in cs do
    if let some prev := base.find? n then
      if (`BoundaryArea).isPrefixOf n || !theoremEntry ci || ci.type != prev.type then
        throw <| IO.userError s!"Unexpected overlap {n}"
      IO.println s!"Shared generated theorem with identical type {n}"
      fresh := fresh.erase n
  let checked ← Environment.replay fresh base
  let mut allAx : CollectAxioms.State := {}
  for (n, ci) in cs do
    if theoremEntry ci then
      allAx := (((CollectAxioms.collect n).run checked).run allAx).2
  for a in allAx.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"Axioms of all replayed theorems {allAx.axioms}"
  for (n, ci) in cs do
    if theoremEntry ci && !(checked.contains n) then
      throw <| IO.userError s!"Missing after replay {n}"
  IO.println s!"PASS. Lean kernel replay for {project.size} modules, {fresh.size} replayed declarations in the dependency closure, {theorems} theorem entries including auxiliary declarations."
