import BoundaryArea.ChartFrame
import BoundaryArea.AlignFrame
import BoundaryArea.StandardFour
import BoundaryArea.Shot

/-! 将同一个欧氏单位方向固定为各极点的内法向，并精确计算余弦。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]

theorem pole_axis {p : (I4).boundary M} {G : Space 4 → Form (Space 4)}
    (he : EqOn G (metricIn I4 (p:M)) (range I4)) (c : Dir) :
    ∃ L : Space 4 ≃L[ℝ] Space 4,
      (∀ a b, G (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) ∧
      (L c = coframe I4 (p:M) (-(height4.normal (p:M)))) ∧
      ∀ z, inner ℝ z (c:Space 4) = ‖height4.raw (p:M)‖⁻¹ * height4.h (L z) := by
  have hu : ‖-(height4.normal (p:M))‖ = 1 := by rw [norm_neg,height4.unit]
  obtain ⟨e,ho⟩ := chart_frame hu he
  have hd : Module.finrank ℝ (Space 4) = 3+1 := by simp [Space]
  obtain ⟨u,hc⟩ := complete_direction (show ‖(c:Space 4)‖ = 1 from mem_sphere_zero_iff_norm.mp c.property) hd
  obtain ⟨L,hL,hg⟩ := aligned_equiv hd hd
    (show Ortho (innerSL ℝ) (Fin.cons (c:Space 4) u) from orthonormal_iff_ite.mp hc) ho
  have ha : L c = coframe I4 (p:M) (-(height4.normal (p:M))) := by
    simpa only [Fin.cons_zero] using hL 0
  refine ⟨L,hg,ha,?_⟩
  intro z
  let v := (coframe I4 (p:M)).symm (L z)
  have hv : coframe I4 (p:M) v = L z := (coframe I4 (p:M)).apply_symm_apply _
  rw [real_inner_comm,← hg,ha,he (show extChartAt I4 (p:M) (p:M) ∈ range I4 from mem_range_self _),
    ← hv,metric_center,inner_neg_left,height4.normal_inner,neg_neg]

end BoundaryArea.Four
