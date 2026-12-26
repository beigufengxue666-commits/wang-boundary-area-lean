import BoundaryArea.ChartChange

/-! 两个重叠图在边界处也给出相同的曲率张量。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}

theorem coeff_continuity (hp : x ∈ (extChartAt I p).source) :
    ContinuousAt (fun y => gammaOn (metricIn I p) (range I) (extChartAt I p y)) x ∧
    ContinuousAt (fun y => fderivWithin ℝ (gammaOn (metricIn I p) (range I)) (range I)
      (extChartAt I p y)) x := by
  have hx : extChartAt I p x ∈ range I := mem_range_self _
  have hpos := (positive_on_chart hp).self_of_nhdsWithin hx
  have ht := regularOn (smooth_on_chart hp) hpos I.uniqueDiffOn hx
  have hc : Tendsto (extChartAt I p) (𝓝 x) (𝓝[range I] (extChartAt I p x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt' hp,Eventually.of_forall fun _ => mem_range_self _⟩
  have hd := ht.fderivWithin_right (m:=0) I.uniqueDiffOn (by simp) hx
  exact ⟨ht.continuousWithinAt.tendsto.comp hc,hd.continuousWithinAt.tendsto.comp hc⟩

theorem curvature_continuity (hp : x ∈ (extChartAt I p).source) {u v w : M → E}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hw : ContinuousAt w x) :
    ContinuousAt (fun y => curvatureOn (metricIn I p) (range I) (extChartAt I p y)
      (u y) (v y) (w y)) x := by
  obtain ⟨ha,hb⟩ := coeff_continuity hp
  have h₁ := ha.clm_apply hu
  have h₂ := ha.clm_apply hv
  let B := fun y => fderivWithin ℝ (gammaOn (metricIn I p) (range I)) (range I) (extChartAt I p y)
  have hB : ContinuousAt (fun y => (B y : Three E)) x := hb
  have h₃ : ContinuousAt (fun y => B y (u y) (v y) (w y)) x :=
    ((hB.clm_apply hu).clm_apply hv).clm_apply hw
  have h₄ : ContinuousAt (fun y => B y (v y) (u y) (w y)) x :=
    ((hB.clm_apply hv).clm_apply hu).clm_apply hw
  exact (h₃.add (h₁.clm_apply (h₂.clm_apply hw))).sub (h₄.add (h₂.clm_apply (h₁.clm_apply hw)))

theorem curvature_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (u v w : E) :
    let L := tangentCoordChange I p q x
    curvatureOn (metricIn I q) (range I) (extChartAt I q x) (L u) (L v) (L w) =
      L (curvatureOn (metricIn I p) (range I) (extChartAt I p x) u v w) := by
  haveI := FiniteDimensional.complete ℝ E
  have hU := inter_mem (extChartAt_source_mem_nhds' hp) (extChartAt_source_mem_nhds' hq)
  have hl : ContinuousAt (tangentCoordChange I p q) x :=
    (continuousOn_tangentCoordChange (I:=I) p q).continuousAt hU
  have hv (a : E) : ContinuousAt (fun y => tangentCoordChange I p q y a) x :=
    hl.clm_apply continuousAt_const
  have ha := curvature_continuity hq (hv u) (hv v) (hv w)
  have hb := hl.clm_apply (curvature_continuity (u:=fun _ => u) (v:=fun _ => v)
    (w:=fun _ => w) hp continuousAt_const continuousAt_const continuousAt_const)
  haveI : (𝓝[I.interior M] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_inside I M x)
  refine tendsto_nhds_unique_of_eventuallyEq
    (ha.continuousWithinAt (s:=I.interior M)) (hb.continuousWithinAt (s:=I.interior M)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with y hy hy'
  exact curvature_change_int hy'.1 hy'.2 hy u v w

omit [FiniteDimensional ℝ E] in
theorem second_change_int {T : E → E} {S : Set E} {z : E} (h : S ∈ 𝓝 z) :
    fderivWithin ℝ (fderivWithin ℝ T S) S z = fderiv ℝ (fderiv ℝ T) z := by
  have he : fderivWithin ℝ T S =ᶠ[𝓝 z] fderiv ℝ T := by
    filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr h)] with y hy
    exact fderivWithin_of_mem_nhds (eventually_mem_set.mp hy)
  exact (fderivWithin_of_mem_nhds (𝕜:=ℝ) (f:=fderivWithin ℝ T S) h).trans he.fderiv_eq

theorem connection_change_on (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (u v : E) :
    let L := tangentCoordChange I p q x
    let T := extChartAt I q ∘ (extChartAt I p).symm
    let z := extChartAt I p x
    fderivWithin ℝ (fderivWithin ℝ T (range I)) (range I) z u v +
        gammaOn (metricIn I q) (range I) (extChartAt I q x) (L u) (L v) =
      L (gammaOn (metricIn I p) (range I) z u v) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hU := inter_mem (extChartAt_source_mem_nhds' hp) (extChartAt_source_mem_nhds' hq)
  have hl : ContinuousAt (tangentCoordChange I p q) x :=
    (continuousOn_tangentCoordChange (I:=I) p q).continuousAt hU
  have hv (a : E) : ContinuousAt (fun y => tangentCoordChange I p q y a) x :=
    hl.clm_apply continuousAt_const
  have hc : Tendsto (extChartAt I p) (𝓝 x) (𝓝[range I] (extChartAt I p x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt' hp,Eventually.of_forall fun _ => mem_range_self _⟩
  have hx : extChartAt I p x ∈ range I := mem_range_self _
  have h₁ := (change_smooth hp hq).fderivWithin_right (m:=2) I.uniqueDiffOn (by norm_num) hx
  have h₂ := h₁.fderivWithin_right (m:=1) I.uniqueDiffOn (by norm_num) hx
  have hd : ContinuousAt (fun y => fderivWithin ℝ (fderivWithin ℝ T (range I)) (range I)
      (extChartAt I p y)) x := h₂.continuousWithinAt.tendsto.comp hc
  have hconst (a : E) : ContinuousAt (fun _ : M => a) x := continuousAt_const
  have ha := ((hd.clm_apply (hconst u)).clm_apply (hconst v)).add
    (((coeff_continuity hq).1.clm_apply (hv u)).clm_apply (hv v))
  have hb := hl.clm_apply (((coeff_continuity hp).1.clm_apply (hconst u)).clm_apply (hconst v))
  haveI : (𝓝[I.interior M] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_inside I M x)
  refine tendsto_nhds_unique_of_eventuallyEq
    (ha.continuousWithinAt (s:=I.interior M)) (hb.continuousWithinAt (s:=I.interior M)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with y hy hy'
  have hn := mem_interior_iff_mem_nhds.mp (interior_chart hy'.1 hy)
  have hn' := mem_interior_iff_mem_nhds.mp (interior_chart hy'.2 hy)
  rw [second_change_int hn,gammaOn_eq hn,gammaOn_eq hn']
  exact connection_change hy'.1 hy'.2 hy u v

end BoundaryArea.LC
