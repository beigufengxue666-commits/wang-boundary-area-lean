import BoundaryArea.ConnectionLaws

/-! 首选坐标图的切映射与切丛平凡化一致。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {p x : M}

theorem chart_push (hp : x ∈ (extChartAt I p).source) (v : TangentSpace I x) :
    (show E from mfderiv I 𝓘(ℝ,E) (extChartAt I p) x v) =
      (trivAt I p).continuousLinearMapAt ℝ x v := by
  have h : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  unfold trivAt
  rw [mfderiv,if_pos (mdifferentiableAt_extChartAt h),
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core h]
  rfl

theorem chart_inverse (x : M) (u : E) :
    (mfderiv I 𝓘(ℝ,E) (extChartAt I x) x).inverse u = liftAt I x x u := by
  have h : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  rw [(isInvertible_mfderiv_extChartAt h).inverse_apply_eq]
  have he := chart_push h (liftAt I x x u)
  exact (he.trans ((trivAt I x).continuousLinearMapAt_symmL (R:=ℝ)
    (FiberBundle.mem_baseSet_trivializationAt _ _ _) u)).symm

end BoundaryArea.LC
