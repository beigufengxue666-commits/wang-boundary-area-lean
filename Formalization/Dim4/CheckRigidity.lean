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
open LC Intrinsic Four SmoothRigidity
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
    [Nonempty ((I4).boundary M)]

local instance two : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

example {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I4 x, ∀ e : Fin 4 → TangentSpace I4 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I4 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I4).boundary M, ∀ v : TangentSpace I4 (x:M),
      height4.h (coframe I4 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height4.raw (x:M)‖⁻¹ * height4.h
        (gammaOn (metricIn I4 (x:M)) (range I4) (extChartAt I4 (x:M) (x:M))
          (coframe I4 (x:M) v) (coframe I4 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    A ≤ S / k^3 ∧ (A = S / k^3 ↔
      ∃ e : M ≃ₘ⟮I4, disk (Space 4) (one_div_pos.mpr hk)⟯ closedBall (0:Space 4) (1/k),
        ∀ (p : M) (u v : TangentSpace I4 p),
          let F : M → Space 4 := fun x => e x
          inner ℝ (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p u)
            (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p v) = inner ℝ u v) :=
  RiemannianArea.riemannian_boundary_area (M:=M) hk hr

example {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I4 x, ∀ e : Fin 4 → TangentSpace I4 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I4 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I4).boundary M, ∀ v : TangentSpace I4 (x:M),
      height4.h (coframe I4 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height4.raw (x:M)‖⁻¹ * height4.h
        (gammaOn (metricIn I4 (x:M)) (range I4) (extChartAt I4 (x:M) (x:M))
          (coframe I4 (x:M) v) (coframe I4 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    A ≤ S / k^3 ∧ (A = S / k^3 ↔
      ∃ e : M ≃ₘ⟮I4, disk (Space 4) (one_div_pos.mpr hk)⟯ closedBall (0:Space 4) (1/k),
        Isometry e ∧
        (fun x => (e x : Space 4)) '' ((I4).boundary M) = sphere (0:Space 4) (1/k) ∧
        ∀ (p : M) (u v : TangentSpace I4 p),
          let F : M → Space 4 := fun x => e x
          inner ℝ (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p u)
            (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p v) = inner ℝ u v) :=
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
  let required := [``BoundaryArea.Four.intrinsic_boundary_area4,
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
