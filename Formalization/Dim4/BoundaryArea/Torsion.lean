import BoundaryArea.ChartPush
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! 由坐标表示的向量场导数得 Mathlib 李括号。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open VectorField Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {x : M} (X Y : ∀ y : M, TangentSpace I y)

theorem chart_pull_field (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) :
    (show E from mpullbackWithin 𝓘(ℝ,E) I (extChartAt I p).symm X (range I) z) =
      fieldIn I p X z := by
  have h : (mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) z).inverse =
      mfderiv I 𝓘(ℝ,E) (extChartAt I p) ((extChartAt I p).symm z) :=
    ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz)
  rw [mpullbackWithin,h]
  exact chart_push ((extChartAt I p).map_target hz) _

theorem bracket_field (x : M) :
    mlieBracket I X Y x =
      liftAt I x x (lieBracketWithin ℝ (fieldIn I x X) (fieldIn I x Y)
        (range I) (extChartAt I x x)) := by
  have hg (W : ∀ y : M, TangentSpace I y) :
      (fun z => (show E from mpullbackWithin 𝓘(ℝ,E) I (extChartAt I x).symm W (range I) z))
        =ᶠ[𝓝[range I] (extChartAt I x x)] fieldIn I x W := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    exact chart_pull_field W x hz
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  rw [mlieBracket,mlieBracketWithin_apply,chart_inverse,preimage_univ,univ_inter]
  unfold lieBracketWithin
  rw [(hg X).fderivWithin_eq_of_mem (𝕜:=ℝ) hz,(hg Y).fderivWithin_eq_of_mem (𝕜:=ℝ) hz]
  exact congrArg₂ (fun a b : E => liftAt I x x
    (fderivWithin ℝ (fieldIn I x Y) (range I) (extChartAt I x x) a -
      fderivWithin ℝ (fieldIn I x X) (range I) (extChartAt I x x) b))
    ((hg X).self_of_nhdsWithin hz) ((hg Y).self_of_nhdsWithin hz)

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)]

theorem covariant_torsion (x : M) :
    covariant I Y x (X x) - covariant I X x (Y x) = mlieBracket I X Y x := by
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  have hg (W : ∀ y : M, TangentSpace I y) :
      fieldIn I x W (extChartAt I x x) = coframe I x (W x) := by
    rw [field_center W hp,coframe,Trivialization.coe_continuousLinearEquivAt_eq]
  have hs := symmetric_on (smooth_on_chart hp) (positive_on_chart hp)
    I.uniqueDiffOn hz (I.range_subset_closure_interior hz) (coframe I x (X x)) (coframe I x (Y x))
  simp only [covariant_formula,bracket_field,lieBracketWithin,hg X,hg Y,hs,map_add,map_sub]
  abel

end BoundaryArea.LC
