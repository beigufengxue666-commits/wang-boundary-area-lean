import BoundaryArea.ConnectionLaws
import BoundaryArea.MetricRuleOn

/-! 内积的流形微分与协变导数相容。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {x : M} {X Y : ∀ y : M, TangentSpace I y}

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)]

theorem covariant_metric (hx : SmoothFieldAt I X x) (hy : SmoothFieldAt I Y x)
    (v : TangentSpace I x) :
    (show ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun y => inner ℝ (X y) (Y y)) x v) =
      inner ℝ (covariant I X x v) (Y x) + inner ℝ (X x) (covariant I Y x v) := by
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  have a := (field_regular X hp hx).differentiableWithinAt le_rfl
  have b := (field_regular Y hp hy).differentiableWithinAt le_rfl
  have he := metric_rule_on (smooth_on_chart hp) (positive_on_chart hp)
    (I.uniqueDiffOn _ hz) hz a b (coframe I x v)
  have hh : (fun z => metricIn I x z (fieldIn I x X z) (fieldIn I x Y z))
      =ᶠ[𝓝[range I] (extChartAt I x x)]
      ((fun y => inner ℝ (X y) (Y y)) ∘ (extChartAt I x).symm) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z h
    have hs := (extChartAt I x).map_target h
    have h₁ := field_lift X hs
    have h₂ := field_lift Y hs
    rw [(extChartAt I x).right_inv h] at h₁ h₂
    rw [metricIn,metricAtPoint_apply,h₁,h₂]
    rfl
  haveI : IsContMDiffRiemannianBundle I 1 E (fun y : M => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n:=2) (by norm_num)
  have hi : ContMDiffAt I 𝓘(ℝ,ℝ) 1 (fun y => inner ℝ (X y) (Y y)) x :=
    ContMDiffAt.inner_bundle (v:=X) (w:=Y) hx hy
  rw [hh.fderivWithin_eq_of_mem (𝕜:=ℝ) hz,scalar_derivative hi v] at he
  simp only [metricIn,(extChartAt I x).left_inv hp,metricAtPoint_apply,
    field_lift X hp,field_lift Y hp] at he
  exact he

end BoundaryArea.LC
