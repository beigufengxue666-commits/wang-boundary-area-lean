import BoundaryArea.MetricInterior
import BoundaryArea.TensorSymmetry

/-! 模型像内部稠密，径向自伴性通过相对连续性传到边界。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem radial_sym_on (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : x ∈ closure (interior S)) (u v w : E) :
    g x (curvatureOn g S x u v v) w = g x (curvatureOn g S x w v v) u := by
  haveI : (𝓝[interior S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hd
  have hc (a b : E) : ContinuousWithinAt (fun y => g y (curvatureOn g S y a v v) b)
      (interior S) x :=
    ((h.continuousWithinAt.clm_apply
      (continuous_curvatureOn h (hp.self_of_nhdsWithin hx) hu hx a v v)).clm_apply
      continuousWithinAt_const).mono interior_subset
  apply tendsto_nhds_unique_of_eventuallyEq (hc u w) (hc w u)
  have h₁ := h.eventually (by simp)
  rw [insert_eq_of_mem hx] at h₁
  have h₂ : ∀ᶠ y in 𝓝[S] x, ∀ᶠ z in 𝓝[S] y, Positive (g z) :=
    eventually_eventually_nhdsWithin.mpr hp
  have hm : 𝓝[interior S] x ≤ 𝓝[S] x := nhdsWithin_mono _ interior_subset
  filter_upwards [h₁.filter_mono hm,h₂.filter_mono hm,self_mem_nhdsWithin]
    with y hy hpy hiy
  have hn : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hiy
  rw [curvatureOn_eq hn]
  exact (metricAt_interior hy hpy hn).radial_sym u v w

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem operator_sym (p : M) (u v w : TangentSpace I p) :
    inner ℝ (operator I p v u) w = inner ℝ (operator I p v w) u := by
  have hp : extChartAt I p p ∈ range I := mem_range_self _
  have hs := radial_sym_on (metricIn_smooth I p) (positive_in I p) I.uniqueDiffOn hp
    (I.range_subset_closure_interior hp) (coframe I p u) (coframe I p v) (coframe I p w)
  unfold metricIn at hs
  rw [(extChartAt I p).left_inv (mem_extChartAt_source p),metricAtPoint_apply,
    metricAtPoint_apply,lift_coframe,lift_coframe] at hs
  exact hs

end BoundaryArea.LC

namespace BoundaryArea.Four
open Intrinsic LC Radial
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]

theorem matrix_sym {p : M} {K : Mat 3} (hk : (ofMetric I M).represents p K) :
    K.transpose = K := by
  obtain ⟨e,_,he⟩ := hk
  ext i j
  rw [Matrix.transpose_apply,he,he]
  exact operator_sym I p _ _ _

end BoundaryArea.Four
