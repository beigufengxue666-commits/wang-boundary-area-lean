import BoundaryArea.MetricSplit
import BoundaryArea.Interior

/-! 逆图的双点 Lipschitz 估计。沿用 Mathlib 4.24.0 中
Mathlib/Geometry/Manifold/Riemannian/Basic.lean 的
eventually_riemannianEDist_le_edist_extChartAt 的线段长度论证，
改为凸邻域中的任意两个端点。原论证 © 2025 Sébastien Gouëzel, Apache 2.0。 -/
noncomputable section
set_option maxHeartbeats 1400000
open Metric Set MeasureTheory Measure Filter Manifold Bundle
open scoped Bundle NNReal ENNReal Topology ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace BoundaryArea.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem chart_lipschitz (p : M) :
    ∃ r > 0, ∃ C : ℝ≥0, 
      let U := ball (extChartAt I p p) r ∩ range I
      U ⊆ (extChartAt I p).target ∧ LipschitzOnWith C (extChartAt I p).symm U := by
  obtain ⟨C,_,hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I p
  have htgt := eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (I:=I) p)
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.eventually_iff.mp (htgt.and hC))
  refine ⟨r,hr,C,fun _ h => (hU h).1,?_⟩
  intro a ha b hb
  let l := ContinuousAffineMap.lineMap (R:=ℝ) a b
  let f := (extChartAt I p).symm ∘ l
  have seg : Set.MapsTo l (Icc 0 1) (ball (extChartAt I p p) r ∩ range I) := by
    apply Set.mapsTo_iff_image_subset.mpr
    simp only [l,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset ha hb
  have hl : Icc 0 1 ⊆ ⇑l ⁻¹' (extChartAt I p).target :=
    fun t ht => (hU (seg ht)).1
  have hd : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 l (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr (ContinuousAffineMap.contDiff _)).contMDiffOn
  rw [IsRiemannianManifold.out (I:=I)]
  refine le_trans (b:=pathELength I f 0 1) ?_ ?_
  · apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm p).comp hd hl
    · simp [f,l,ContinuousAffineMap.coe_lineMap_eq]
    · simp [f,l,ContinuousAffineMap.coe_lineMap_eq]
  rw [← lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hcomp : mfderivWithin 𝓘(ℝ) I f (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) (l t)) ∘L
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) l (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hl ht)
    · exact hd.mdifferentiableOn le_rfl t ht
    · exact hl.trans (preimage_mono (extChartAt_target_subset_range p))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hv : mfderivWithin 𝓘(ℝ) I f (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) (l t))
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) l (Icc 0 1) t 1) := congr($hcomp 1)
  rw [hv]
  apply (ContinuousLinearMap.le_opNorm_enorm _ _).trans
  gcongr
  · exact (hU (seg ht)).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end BoundaryArea.Intrinsic
