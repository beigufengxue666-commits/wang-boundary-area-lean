import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! 任意首选图把流形内点送到模型像的内点。 -/
noncomputable section
open Set Manifold Filter Topology
open scoped Manifold
namespace BoundaryArea.Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem interior_chart {p x : M} (hp : x ∈ (extChartAt I p).source)
    (hi : x ∈ I.interior M) : extChartAt I p x ∈ interior (range I) := by
  let g : E → E := extChartAt I p ∘ (extChartAt I x).symm
  let a := extChartAt I x x
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hv : a ∈ ((extChartAt I x).symm.trans (extChartAt I p)).source :=
    ⟨(extChartAt I x).map_source hx,by
      change (extChartAt I x).symm (extChartAt I x x) ∈ (extChartAt I p).source
      rwa [(extChartAt I x).left_inv hx]⟩
  have hn : range I ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hi
  have hg : ContDiffAt ℝ 1 g a :=
    (contDiffWithinAt_ext_coord_change (n:=1) p x hv).contDiffAt hn
  have hd : HasFDerivAt g (tangentCoordChange I x p x) a :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hx,hp⟩).hasFDerivAt hn
  have hs : Function.Surjective (tangentCoordChange I x p x) := by
    intro v
    exact ⟨tangentCoordChange I p x x v,
      (tangentCoordChange_comp ⟨⟨hp,hx⟩,hp⟩).trans (tangentCoordChange_self hp)⟩
  have hm : map g (𝓝 a) = 𝓝 (g a) :=
    (hg.hasStrictFDerivAt' hd le_rfl).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  have he : g a = extChartAt I p x := by
    unfold g a
    rw [Function.comp_apply,(extChartAt I x).left_inv hx]
  rw [mem_interior_iff_mem_nhds,← he,← hm]
  exact Filter.mem_map.mpr (show g ⁻¹' range I ∈ 𝓝 a from
    Filter.mem_of_superset univ_mem (fun z _ => ⟨chartAt H p ((extChartAt I x).symm z),rfl⟩))

end BoundaryArea.Intrinsic
