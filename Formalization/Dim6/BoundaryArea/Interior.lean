import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! 带角流形的内部判别与稠密性。内部由 Mathlib 的首选图定义。
用坐标变换导数的满射性和逆函数定理验证任意首选图都可判别。 -/
noncomputable section
open Set Manifold Filter Topology
open scoped Manifold
namespace BoundaryArea.Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem chart_interior {p x : M} (hp : x ∈ (extChartAt I p).source)
    (hi : extChartAt I p x ∈ interior (range I)) : x ∈ I.interior M := by
  let g : E → E := extChartAt I x ∘ (extChartAt I p).symm
  let a := extChartAt I p x
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hv : a ∈ ((extChartAt I p).symm.trans (extChartAt I x)).source :=
    ⟨(extChartAt I p).map_source hp,by
      change (extChartAt I p).symm (extChartAt I p x) ∈ (extChartAt I x).source
      rwa [(extChartAt I p).left_inv hp]⟩
  have hn : range I ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hi
  have hg : ContDiffAt ℝ 1 g a :=
    (contDiffWithinAt_ext_coord_change (n:=1) x p hv).contDiffAt hn
  have hd : HasFDerivAt g (tangentCoordChange I p x x) a :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hp,hx⟩).hasFDerivAt hn
  have hs : Function.Surjective (tangentCoordChange I p x x) := by
    intro v
    exact ⟨tangentCoordChange I x p x v,
      (tangentCoordChange_comp ⟨⟨hx,hp⟩,hx⟩).trans (tangentCoordChange_self hx)⟩
  have hm : map g (𝓝 a) = 𝓝 (g a) :=
    (hg.hasStrictFDerivAt' hd le_rfl).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  have he : g a = extChartAt I x x := by
    unfold g a
    rw [Function.comp_apply,(extChartAt I p).left_inv hp]
  change extChartAt I x x ∈ interior (range I)
  rw [mem_interior_iff_mem_nhds,← he,← hm]
  exact Filter.mem_map.mpr (show g ⁻¹' range I ∈ 𝓝 a from
    Filter.mem_of_superset univ_mem (fun z _ => ⟨chartAt H x ((extChartAt I p).symm z),rfl⟩))

variable (I M) in
theorem open_inside : IsOpen (I.interior M) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hv : extChartAt I x x ∈ interior (range I) := hx
  have ht := (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (isOpen_interior.mem_nhds hv)
  exact Filter.mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I:=I) x) ht)
    (fun _ h => chart_interior h.1 h.2)

variable (I M) in
theorem dense_inside : Dense (I.interior M) := by
  intro x
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hc := extChartAt_target_subset_closure_interior ((extChartAt I x).map_source hx)
  rw [mem_closure_iff]
  intro U hu hxU
  have hn := (continuousAt_extChartAt_symm (I:=I) x).preimage_mem_nhds
    (hu.mem_nhds (by rwa [(extChartAt I x).left_inv hx]))
  obtain ⟨y,hy,hi⟩ := mem_closure_iff_nhds.mp hc _ hn
  have ht := interior_subset hi
  refine ⟨(extChartAt I x).symm y,hy,chart_interior ((extChartAt I x).map_target ht) ?_⟩
  rw [(extChartAt I x).right_inv ht]
  exact interior_mono (extChartAt_target_subset_range _) hi

end BoundaryArea.Intrinsic
