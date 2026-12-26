import BoundaryArea.BundleSmooth
import BoundaryArea.MetricInterior

/-! 非中心点处的图中度量。使用任意包含该点的首选切丛平凡化。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
open Manifold Bundle Filter Topology Set ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [hmetric : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p x : M}

theorem smooth_on_chart (hp : x ∈ (extChartAt I p).source) :
    ContDiffWithinAt ℝ 2 (metricIn I p) (range I) (extChartAt I p x) := by
  haveI : IsManifold I (2+1) M := (inferInstance : IsManifold I 3 M)
  haveI : ContMDiffVectorBundle 2 E (fun y : M => TangentSpace I y) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨g,hg,h⟩ := hmetric.exists_contMDiff
  let τ := trivializationAt (Form E) (fun z : M =>
    TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) p
  have hx : x ∈ (trivAt I p).baseSet := by
    change x ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have hx' : x ∈ τ.baseSet := by
    have hu : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
    simp [τ,Form,hu]
  have hs := (τ.contMDiffAt_section_iff (IB:=I) (n:=2) hx').mp (hg x)
  have ht : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p) x := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [(trivAt I p).open_baseSet.mem_nhds hx] with y hy
    ext u v
    unfold τ
    rw [metricAtPoint_apply,h,hom_trivializationAt_apply]
    have h₃ : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by simp
    rw [inCoordinates_apply_eq₂ hy hy h₃]
    simp [liftAt,trivAt]
  have hc := contMDiffWithinAt_extChartAt_symm_range (n:=2) p ((extChartAt I p).map_source hp)
  have ha : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p)
      ((extChartAt I p).symm (extChartAt I p x)) := by rwa [(extChartAt I p).left_inv hp]
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (ha.comp_contMDiffWithinAt _ hc)

omit hmetric in
theorem positive_on_chart (hp : x ∈ (extChartAt I p).source) :
    ∀ᶠ y in 𝓝[range I] (extChartAt I p x), Positive (metricIn I p y) := by
  have ht : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  have hu : (trivAt I p).baseSet ∈ 𝓝 x := by
    change (chartAt H p).source ∈ 𝓝 x
    rw [← extChartAt_source I]
    exact extChartAt_source_mem_nhds' hp
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu)] with z hz
  exact metric_positive I hz

theorem metric_on_chart (hp : x ∈ (extChartAt I p).source)
    (hi : extChartAt I p x ∈ interior (range I)) :
    MetricAt (metricIn I p) (extChartAt I p x) :=
  metricAt_interior (smooth_on_chart hp) (positive_on_chart hp) (mem_interior_iff_mem_nhds.mp hi)

end BoundaryArea.LC
