import BoundaryArea.TangentMetric
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! 切丛度量的光滑性在模型的相对邻域内成立，包括边界处。 -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open Manifold Bundle Filter Topology Set ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [hmetric : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem metricIn_smooth (p : M) :
    ContDiffWithinAt ℝ 2 (metricIn I p) (range I) (extChartAt I p p) := by
  obtain ⟨g,hg,h⟩ := hmetric.exists_contMDiff
  have hs := hg p
  rw [contMDiffAt_section] at hs
  have ht : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p) p := by
    apply hs.congr_of_eventuallyEq
    have hu : (trivAt I p).baseSet ∈ 𝓝 p := (trivAt I p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    filter_upwards [hu] with y hy
    ext u v
    rw [metricAtPoint_apply,h,hom_trivializationAt_apply]
    have h₃ : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by simp
    rw [inCoordinates_apply_eq₂ hy hy h₃]
    simp [liftAt,trivAt]
  exact (contMDiffAt_iff.mp ht).2

end BoundaryArea.LC
