import RiemannianArea
import Lean.Util.CollectAxioms

/-! 对两个公开结论分别独立指定完整类型并检查依赖。 -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold
namespace BoundaryArea.CheckRigidity
open LC Intrinsic Eight SmoothRigidity
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
    [Nonempty ((I8).boundary M)]

local instance two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

example {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    A ≤ S / k^7 ∧ (A = S / k^7 ↔
      ∃ e : M ≃ₘ⟮I8, disk (Space 8) (one_div_pos.mpr hk)⟯ closedBall (0:Space 8) (1/k),
        ∀ (p : M) (u v : TangentSpace I8 p),
          let F : M → Space 8 := fun x => e x
          inner ℝ (show Space 8 from mfderiv I8 𝓘(ℝ,Space 8) F p u)
            (show Space 8 from mfderiv I8 𝓘(ℝ,Space 8) F p v) = inner ℝ u v) :=
  RiemannianArea.riemannian_boundary_area (M:=M) hk hr

example {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    A ≤ S / k^7 ∧ (A = S / k^7 ↔
      ∃ e : M ≃ₘ⟮I8, disk (Space 8) (one_div_pos.mpr hk)⟯ closedBall (0:Space 8) (1/k),
        Isometry e ∧
        (fun x => (e x : Space 8)) '' ((I8).boundary M) = sphere (0:Space 8) (1/k) ∧
        ∀ (p : M) (u v : TangentSpace I8 p),
          let F : M → Space 8 := fun x => e x
          inner ℝ (show Space 8 from mfderiv I8 𝓘(ℝ,Space 8) F p u)
            (show Space 8 from mfderiv I8 𝓘(ℝ,Space 8) F p v) = inner ℝ u v) :=
  RiemannianArea.boundary_area (M:=M) hk hr

end BoundaryArea.CheckRigidity
end

#check BoundaryArea.RiemannianArea.riemannian_boundary_area
#print axioms BoundaryArea.RiemannianArea.riemannian_boundary_area
#print axioms BoundaryArea.RiemannianArea.boundary_area

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := ``BoundaryArea.RiemannianArea.riemannian_boundary_area
  let (_,s) := ((CollectAxioms.collect root).run env).run {}
  for ax in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  let required := [``BoundaryArea.Explicit.boundary_area,
    ``BoundaryArea.SmoothRigidity.wall_disk,
    ``BoundaryArea.SmoothRigidity.centered,
    ``BoundaryArea.SmoothRigidity.rigid_family,
    ``BoundaryArea.SmoothRigidity.spoke_dist,
    ``BoundaryArea.SmoothRigidity.representation,
    ``BoundaryArea.SmoothRigidity.smooth_forward,
    ``BoundaryArea.SmoothRigidity.smooth_backward,
    ``BoundaryArea.SmoothRigidity.pullback,
    ``BoundaryArea.SmoothRigidity.maps_interior,
    ``BoundaryArea.SmoothRigidity.inside,
    ``BoundaryArea.SmoothRigidity.length_image,
    ``BoundaryArea.SmoothRigidity.lift_segment,
    ``BoundaryArea.SmoothRigidity.isometry_of_pullback,
    ``BoundaryArea.SmoothRigidity.pure_iff,
    ``BoundaryArea.SmoothRigidity.round_iff,
    ``BoundaryArea.RiemannianArea.boundary_area]
  for n in required do
    unless s.visited.contains n do throwError "{root} does not use {n}"
  logInfo m!"PASS. Verified dependencies {required}"
