import Eight.Setup


/-! ## ActualPull -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 两张实际的切丛坐标图上的度量拉回等式。相对导数版本也适用于边界。 -/
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
open Manifold Set Filter Bundle Topology
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {p q x : M}

theorem lift_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (v : E) :
    liftAt I q x (tangentCoordChange I p q x v) = liftAt I p x v := by
  have hp' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hq' : x ∈ (chartAt H q).source := by rwa [← extChartAt_source I]
  unfold liftAt trivAt
  rw [TangentBundle.symmL_trivializationAt_eq_core hq',
    TangentBundle.symmL_trivializationAt_eq_core hp']
  exact tangentCoordChange_comp (I:=I) (w:=p) (x:=q) (y:=x) (z:=x) (v:=v)
    ⟨⟨hp,hq⟩,mem_extChartAt_source x⟩

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem metric_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (u v : E) :
    metricIn I p (extChartAt I p x) u v =
      metricIn I q (extChartAt I q x)
        (tangentCoordChange I p q x u) (tangentCoordChange I p q x v) := by
  rw [metricIn,metricIn,(extChartAt I p).left_inv hp,(extChartAt I q).left_inv hq,
    metricAtPoint_apply,metricAtPoint_apply,lift_change hp hq,lift_change hp hq]

theorem relative_pulls (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    ∀ᶠ y in 𝓝[range I] (extChartAt I p x), ∀ u v, metricIn I p y u v =
      metricIn I q (T y) (fderivWithin ℝ T (range I) y u) (fderivWithin ℝ T (range I) y v) := by
  dsimp only
  have ht := extChartAt_target_mem_nhdsWithin' hp
  have ho : (extChartAt I q).source ∈ 𝓝 x := (extChartAt_source_mem_nhds' hq)
  have hc : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  filter_upwards [ht,hc ho] with y hy hz
  intro u v
  have he := metric_change ((extChartAt I p).map_target hy)
    (show (extChartAt I p).symm y ∈ (extChartAt I q).source from hz) u v
  rw [tangentCoordChange_def,(extChartAt I p).right_inv hy] at he
  exact he

theorem chart_pulls (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : extChartAt I p x ∈ interior (range I)) :
    Pulls (extChartAt I q ∘ (extChartAt I p).symm) (metricIn I p) (metricIn I q)
      (extChartAt I p x) := by
  have h := relative_pulls hp hq
  dsimp only at h
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at h
  unfold Pulls
  filter_upwards [h,isOpen_interior.mem_nhds hi] with y hy hiy
  intro u v
  have hn := mem_interior_iff_mem_nhds.mp hiy
  simpa only [partialD,fderivWithin_of_mem_nhds hn] using hy u v

end BoundaryArea.LC
end
end

/-! ## ChartChange -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 在实际的流形图中核对联络和曲率的变换律。 -/
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open Manifold Set Filter Bundle Topology
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem change_smooth (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    ContDiffWithinAt ℝ 3 (extChartAt I q ∘ (extChartAt I p).symm) (range I)
      (extChartAt I p x) := by
  have hv : extChartAt I p x ∈ ((extChartAt I p).symm.trans (extChartAt I q)).source :=
    ⟨(extChartAt I p).map_source hp,by
      change (extChartAt I p).symm (extChartAt I p x) ∈ (extChartAt I q).source
      rwa [(extChartAt I p).left_inv hp]⟩
  exact contDiffWithinAt_ext_coord_change (n:=3) q p hv

theorem connection_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u v : E) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    let z := extChartAt I p x
    fderiv ℝ (fderiv ℝ T) z u v +
        gamma (metricIn I q) (extChartAt I q x)
          (tangentCoordChange I p q x u) (tangentCoordChange I p q x v) =
      tangentCoordChange I p q x (gamma (metricIn I p) z u v) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hp' := interior_chart hp hi
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hp'
  have ha : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hk : MetricAt (metricIn I q) (T z) := by rw [ha]; exact metric_on_chart hq (interior_chart hq hi)
  have ht : ContDiffAt ℝ 2 T z := ((change_smooth hp hq).contDiffAt hn).of_le (by norm_num)
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  have he := (chart_pulls hp hq hp').connection (metric_on_chart hp hp') hk ht u v
  rw [nabla,partialD_twice u v ht] at he
  change fderiv ℝ (fderiv ℝ T) z u v +
    gamma (metricIn I q) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) =
    fderiv ℝ T z (gamma (metricIn I p) z u v) at he
  rw [hd,ha] at he
  exact he

theorem curvature_change_int (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u v w : E) :
    let L := tangentCoordChange I p q x
    curvatureOn (metricIn I q) (range I) (extChartAt I q x) (L u) (L v) (L w) =
      L (curvatureOn (metricIn I p) (range I) (extChartAt I p x) u v w) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hp' := interior_chart hp hi
  have hq' := interior_chart hq hi
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hp'
  have ha : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hk : MetricAt (metricIn I q) (T z) := by rw [ha]; exact metric_on_chart hq hq'
  have ht : ContDiffAt ℝ 3 T z := (change_smooth hp hq).contDiffAt hn
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  have he := (chart_pulls hp hq hp').curvature (metric_on_chart hp hp') hk ht u v w
  change tensor (metricIn I q) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) (fderiv ℝ T z w) =
    fderiv ℝ T z (tensor (metricIn I p) z u v w) at he
  rw [hd,ha] at he
  dsimp only
  rw [curvatureOn_eq (mem_interior_iff_mem_nhds.mp hq'),curvatureOn_eq hn]
  exact he

end BoundaryArea.LC
end
end

/-! ## BoundaryChange -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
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
end
end

/-! ## FieldChart -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 将流形向量场写入任意首选图，并证明图之间的转换。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {p q x : M} (X : ∀ y : M, TangentSpace I y)

def fieldIn (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (p : M)
    (X : ∀ y : M, TangentSpace I y) (z : E) : E :=
  let y := (extChartAt I p).symm z
  (trivAt I p).continuousLinearMapAt ℝ y (X y)

theorem field_center (hp : x ∈ (extChartAt I p).source) :
    fieldIn I p X (extChartAt I p x) = (trivAt I p).continuousLinearMapAt ℝ x (X x) := by
  exact congrArg (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y))
    ((extChartAt I p).left_inv hp)

theorem field_lift (hp : x ∈ (extChartAt I p).source) :
    liftAt I p x (fieldIn I p X (extChartAt I p x)) = X x := by
  rw [field_center X hp]
  apply Trivialization.symmL_continuousLinearMapAt
  change x ∈ (chartAt H p).source
  rwa [← extChartAt_source I]

theorem field_change (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    fieldIn I q X (extChartAt I q x) =
      tangentCoordChange I p q x (fieldIn I p X (extChartAt I p x)) := by
  have h : x ∈ (trivAt I q).baseSet := by
    change x ∈ (chartAt H q).source
    rwa [← extChartAt_source I]
  rw [field_center X hq]
  conv_lhs => rw [← field_lift X hp,← lift_change hp hq]
  exact (trivAt I q).continuousLinearMapAt_symmL (R:=ℝ) h _

def SmoothFieldAt (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (X : ∀ y : M, TangentSpace I y) (x : M) : Prop :=
  ContMDiffAt I (I.prod 𝓘(ℝ,E)) 1 (fun y => TotalSpace.mk' E y (X y)) x

theorem field_regular (hp : x ∈ (extChartAt I p).source) (hs : SmoothFieldAt I X x) :
    ContDiffWithinAt ℝ 1 (fieldIn I p X) (range I) (extChartAt I p x) := by
  have hx : x ∈ (trivAt I p).baseSet := by
    change x ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have ht := ((trivAt I p).contMDiffAt_section_iff (IB:=I) (n:=1) hx).mp hs
  have hg : ContMDiffAt I 𝓘(ℝ,E) 1
      (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y)) x := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [(trivAt I p).open_baseSet.mem_nhds hx] with y hy
    have hy' : y ∈ (chartAt H p).source := hy
    unfold trivAt
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
    rfl
  have hc := contMDiffWithinAt_extChartAt_symm_range (n:=1) p ((extChartAt I p).map_source hp)
  have ha : ContMDiffAt I 𝓘(ℝ,E) 1 (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y))
      ((extChartAt I p).symm (extChartAt I p x)) := by rwa [(extChartAt I p).left_inv hp]
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (ha.comp_contMDiffWithinAt _ hc)

theorem field_germ (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    fieldIn I q X ∘ T =ᶠ[𝓝[range I] (extChartAt I p x)]
      fun z => fderivWithin ℝ T (range I) z (fieldIn I p X z) := by
  have hc : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  dsimp only
  filter_upwards [extChartAt_target_mem_nhdsWithin' hp,hc (extChartAt_source_mem_nhds' hq)]
    with z hz hu
  have he := field_change X ((extChartAt I p).map_target hz)
    (show (extChartAt I p).symm z ∈ (extChartAt I q).source from hu)
  rw [tangentCoordChange_def,(extChartAt I p).right_inv hz] at he
  exact he

end BoundaryArea.LC
end
end

/-! ## CovariantField -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! Levi-Civita 协变导数，输入为流形上的向量场，输出为实际切空间上的线性映射。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {p q x : M} {X : ∀ y : M, TangentSpace I y}

theorem field_derivative_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hs : SmoothFieldAt I X x) (u : E) :
    let z := extChartAt I p x
    let L := tangentCoordChange I p q x
    let T := extChartAt I q ∘ (extChartAt I p).symm
    fderivWithin ℝ (fieldIn I q X) (range I) (extChartAt I q x) (L u) =
      L (fderivWithin ℝ (fieldIn I p X) (range I) z u) +
      fderivWithin ℝ (fderivWithin ℝ T (range I)) (range I) z u (fieldIn I p X z) := by
  let z := extChartAt I p x
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hx : z ∈ range I := mem_range_self _
  have h₀ : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have h₁ := ((field_regular X hp hs).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular X hq hs).differentiableWithinAt le_rfl).hasFDerivWithinAt
  rw [← h₀] at h₂
  have h₃ : MapsTo T (range I) (range I) := fun _ _ => mem_range_self _
  have ha := h₂.comp z (hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩) h₃
  have hb := (change_smooth hp hq).fderivWithin_right (m:=2) I.uniqueDiffOn (by norm_num) hx
  have hd := ((hb.differentiableWithinAt (by norm_num)).hasFDerivWithinAt).clm_apply h₁
  have he := (ha.fderivWithin (I.uniqueDiffOn _ hx)).symm.trans
    (((field_germ X hp hq).fderivWithin_eq_of_mem (𝕜:=ℝ) hx).trans
      (hd.fderivWithin (I.uniqueDiffOn _ hx)))
  rw [h₀] at he
  exact congrArg (fun A : E →L[ℝ] E => A u) he

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

def nablaIn (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (p : M) (X : ∀ y : M, TangentSpace I y) (z : E) : E →L[ℝ] E :=
  fderivWithin ℝ (fieldIn I p X) (range I) z +
    (gammaOn (metricIn I p) (range I) z).flip (fieldIn I p X z)

def covariant (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (X : ∀ y : M, TangentSpace I y) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (liftAt I x x).toLinearMap.comp
    ((nablaIn I x X (extChartAt I x x)).toLinearMap.comp (coframe I x).toLinearEquiv.toLinearMap)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem nabla_change (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source)
    (hs : SmoothFieldAt I X x) (u : E) :
    nablaIn I q X (extChartAt I q x) (tangentCoordChange I p q x u) =
      tangentCoordChange I p q x (nablaIn I p X (extChartAt I p x) u) := by
  have he := field_derivative_change hp hq hs u
  have hc := connection_change_on hp hq u (fieldIn I p X (extChartAt I p x))
  dsimp only at he hc
  simp only [nablaIn,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply]
  rw [field_change X hp hq,he,add_assoc,hc,map_add]

theorem covariant_in_chart (hp : x ∈ (extChartAt I p).source) (hs : SmoothFieldAt I X x)
    (u : E) : covariant I X x (liftAt I p x u) =
      liftAt I p x (nablaIn I p X (extChartAt I p x) u) := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hl : coframe I x (liftAt I p x u) = tangentCoordChange I p x x u := by
    rw [← lift_change hp hx]
    exact (coframe I x).apply_symm_apply _
  change liftAt I x x (nablaIn I x X (extChartAt I x x) (coframe I x (liftAt I p x u))) = _
  rw [hl,nabla_change hp hx hs,lift_change hp hx]

end BoundaryArea.LC
end
end

/-! ## ConnectionLaws -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 流形向量场上的实线性与 Leibniz 法则。标量微分与 Mathlib 的 mfderiv 核对。 -/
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

theorem covariant_formula (X : ∀ y : M, TangentSpace I y) (v : TangentSpace I x) :
    let z := extChartAt I x x
    let u := coframe I x v
    covariant I X x v = liftAt I x x
      (fderivWithin ℝ (fieldIn I x X) (range I) z u +
        gammaOn (metricIn I x) (range I) z u (fieldIn I x X z)) := rfl

theorem covariant_add (hx : SmoothFieldAt I X x) (hy : SmoothFieldAt I Y x)
    (v : TangentSpace I x) :
    covariant I (fun y => X y + Y y) x v = covariant I X x v + covariant I Y x v := by
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  have he : fieldIn I x (fun y => X y + Y y) = fieldIn I x X + fieldIn I x Y := by
    ext z
    simp only [fieldIn,map_add,Pi.add_apply]
  have h₁ := ((field_regular X hp hx).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular Y hp hy).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have hd := (h₁.add h₂).fderivWithin (I.uniqueDiffOn _ hz)
  simp only [covariant_formula,he,hd,add_apply,Pi.add_apply,map_add]
  abel

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem center_vector (v : TangentSpace I x) :
    coframe I x v = (show E from v) := by
  have hp : x ∈ (chartAt H x).source := mem_chart_source _ _
  rw [coframe,Trivialization.coe_continuousLinearEquivAt_eq]
  unfold trivAt
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp]
  exact tangentCoordChange_self (I:=I) (v:=(show E from v)) (mem_extChartAt_source x)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem scalar_derivative {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 1 f x) (v : TangentSpace I x) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x)
      (coframe I x v) = (show ℝ from mfderiv I 𝓘(ℝ,ℝ) f x v) := by
  rw [center_vector,mfderiv,if_pos (hf.mdifferentiableAt le_rfl)]
  rfl

theorem covariant_leibniz {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 1 f x)
    (hx : SmoothFieldAt I X x) (v : TangentSpace I x) :
    covariant I (fun y => f y • X y) x v =
      (show ℝ from mfderiv I 𝓘(ℝ,ℝ) f x v) • X x + f x • covariant I X x v := by
  let F := f ∘ (extChartAt I x).symm
  let z := extChartAt I x x
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : z ∈ range I := mem_range_self _
  have hF : ContDiffWithinAt ℝ 1 F (range I) z := (contMDiffAt_iff.mp hf).2
  have he : fieldIn I x (fun y => f y • X y) = F • fieldIn I x X := by
    ext y
    change fieldIn I x (fun y => f y • X y) y = F y • fieldIn I x X y
    simp only [fieldIn,map_smul,F,Function.comp_apply]
  have h₁ := (hF.differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular X hp hx).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have hd := (h₁.smul h₂).fderivWithin (I.uniqueDiffOn _ hz)
  have hv : F (extChartAt I x x) = f x := by simp only [F,Function.comp_apply,(extChartAt I x).left_inv hp]
  unfold z at hd
  have hf' := scalar_derivative hf v
  change fderivWithin ℝ F _ _ _ = _ at hf'
  have hsm (y : E) : (F • fieldIn I x X) y = F y • fieldIn I x X y := rfl
  simp only [covariant_formula,he,hd,hsm,hv,add_apply,smul_apply,smulRight_apply,
    hf',map_add,map_smul,field_lift X hp,smul_add]
  abel

end BoundaryArea.LC
end
end

/-! ## ChartPush -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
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
end
end

/-! ## HalfSpray -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 半空间上相对光滑的喷流。用投影到半空间的 Lipschitz 映射得到邻域上的方程。 -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Filter Topology Set
open scoped NNReal ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {S : Set E} {x : E}

def sprayOn (g : E → Form E) (S : Set E) (q : E × E) :=
  (q.2, -gammaOn g S q.1 q.2 q.2)

theorem retract_half (h : E →L[ℝ] ℝ) (w : E) (hw : h w = 1) :
    ∃ (r : E × E → E × E) (K : ℝ≥0), LipschitzWith K r ∧
      (∀ q, 0 ≤ h (r q).1) ∧ ∀ q : E × E, 0 ≤ h q.1 → r q = q := by
  let L := (-h).comp (ContinuousLinearMap.fst ℝ E E)
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (w,(0:E))
  let B := (ContinuousLinearMap.id ℝ (E × E)).coprod (ContinuousLinearMap.id ℝ (E × E))
  have hl := B.lipschitz.comp ((ContinuousLinearMap.id ℝ (E × E)).lipschitz.prodMk
    (T.lipschitz.comp (L.lipschitz.max_const 0)))
  refine ⟨fun q => q + (max (-h q.1) 0) • (w,(0:E)),_,hl,?_,?_⟩
  · intro q
    change 0 ≤ h (q.1 + (max (-h q.1) 0) • w)
    rw [map_add,map_smul,smul_eq_mul,hw,mul_one]
    exact neg_le_iff_add_nonneg'.mp (le_max_left _ _)
  · intro q hq
    dsimp only
    rw [max_eq_right (neg_nonpos.mpr hq),zero_smul,add_zero]

variable [FiniteDimensional ℝ E]

theorem sprayOn_smooth (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (v : E) :
    ContDiffWithinAt ℝ 1 (sprayOn g S) (S ×ˢ univ) (x,v) := by
  have hf : ContDiffWithinAt ℝ 1 (Prod.fst : E × E → E) (S ×ˢ univ) (x,v) :=
    contDiffAt_fst.contDiffWithinAt
  have hv : ContDiffWithinAt ℝ 1 (Prod.snd : E × E → E) (S ×ˢ univ) (x,v) :=
    contDiffAt_snd.contDiffWithinAt
  have ha := (regularOn h p hu hx).comp (x,v) hf (fun _ hq => hq.1)
  exact hv.prodMk ((ha.clm_apply hv).clm_apply hv).neg

theorem extend_spray (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (v : E) (hs : Convex ℝ S)
    (a : E →L[ℝ] ℝ) (w : E) (hw : a w = 1) (he : S = {z | 0 ≤ a z}) :
    ∃ (f : E × E → E × E) (U : Set (E × E)) (K : ℝ≥0),
      U ∈ 𝓝 (x,v) ∧ LipschitzOnWith K f U ∧
      ∀ q : E × E, q.1 ∈ S → f q = sprayOn g S q := by
  obtain ⟨K,U,hU,hL⟩ := (sprayOn_smooth h p hu hx v).exists_lipschitzOnWith
    (hs.prod (convex_univ))
  obtain ⟨r,B,hr,hm,hf⟩ := retract_half a w hw
  have hh (z : E) : z ∈ S ↔ 0 ≤ a z := by rw [he]; rfl
  have ht : Tendsto r (𝓝 (x,v)) (𝓝[S ×ˢ univ] (x,v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun q => ⟨(hh _).mpr (hm q),mem_univ _⟩⟩
    have H := hr.continuous.continuousAt (x:=(x,v))
    simpa only [hf (x,v) ((hh _).mp hx)] using H.tendsto
  exact ⟨sprayOn g S ∘ r,r ⁻¹' U,_,ht hU,hL.comp hr.lipschitzOnWith (fun _ hq => hq),
    fun q hq => congrArg (sprayOn g S) (hf q ((hh _).mp hq))⟩

end BoundaryArea.LC
end
end

/-! ## Inward -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 标准半空间的边界点和严格向内的任意初速度，产生短时进入内部的坐标测地线。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight

theorem enters {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (hz : f 0 = 0) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  have ht := hf.tendsto_slope_zero_right.eventually (eventually_gt_nhds ha)
  filter_upwards [ht,self_mem_nhdsWithin] with t he hp
  have h₀ : 0 < t := hp
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at he
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h₀.le) hn)) he

local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 1 M] [RiemannianBundle (fun x : M => TangentSpace I8 x)]
    [IsContMDiffRiemannianBundle I8 2 (Space 8) (fun x : M => TangentSpace I8 x)]

theorem inward_geodesic (p : (I8).boundary M) (w : TangentSpace I8 (p:M))
    (hw : inner ℝ (height8.normal (p:M)) w < 0) :
    let x := extChartAt I8 (p:M) (p:M)
    let g := metricIn I8 (p:M)
    let u := coframe I8 (p:M) w
    ∃ c v : ℝ → Space 8, c 0 = x ∧ v 0 = u ∧ HasDerivAt c u 0 ∧
      HasDerivAt v (-gammaOn g (range I8) x u u) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ (extChartAt I8 (p:M)).target ∧
        (extChartAt I8 (p:M)).symm (c t) ∈ (I8).interior M ∧ GeodesicAt g c v t := by
  let x := extChartAt I8 (p:M) (p:M)
  let g := metricIn I8 (p:M)
  let u := coframe I8 (p:M) w
  have hx : x ∈ range I8 := mem_range_self _
  have h₀ : height8.h x = 0 := height8.zero_height p
  have h₁ : 0 < height8.h u := by
    rw [Height.normal_inner,neg_lt_zero] at hw
    exact pos_of_mul_pos_right hw (by positivity)
  let n := EuclideanSpace.single (0:Fin 8) (1:ℝ)
  have hn : height8.h n = 1 := by
    change EuclideanSpace.single (0:Fin 8) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  obtain ⟨F,U,K,hU,hK,hF⟩ := extend_spray (metricIn_smooth I8 (p:M))
    ((positive_in I8 (p:M)).self_of_nhdsWithin hx) (I8).uniqueDiffOn hx u
    (I8).convex_range height8.h n hn height8.model
  obtain ⟨q,hq,hd⟩ := picard_local hU hK
  let c := fun t => (q t).1
  let v := fun t => (q t).2
  have H (t : ℝ) (ht : HasDerivAt q (F (q t)) t) (hc : c t ∈ range I8) :
      HasDerivAt c (v t) t ∧ HasDerivAt v (-gammaOn g (range I8) (c t) (v t) (v t)) t := by
    rw [hF (q t) hc] at ht
    exact ⟨(ContinuousLinearMap.fst ℝ (Space 8) (Space 8)).hasFDerivAt.comp_hasDerivAt t ht,
      (ContinuousLinearMap.snd ℝ (Space 8) (Space 8)).hasFDerivAt.comp_hasDerivAt t ht⟩
  have hc : c 0 = x := congrArg Prod.fst hq
  have hv : v 0 = u := congrArg Prod.snd hq
  have hs := H 0 hd.self_of_nhds (hc.symm ▸ hx)
  rw [hc,hv] at hs
  refine ⟨c,v,hc,hv,hs.1,hs.2,?_⟩
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < height8.h (c t) :=
    enters (height8.h.hasFDerivAt.comp_hasDerivAt 0 hs.1) (by simp only [hc,h₀]) h₁
  have hT : Tendsto c (𝓝[>] 0) (𝓝[range I8] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← hc]; exact hs.1.continuousAt.continuousWithinAt
    · rw [height8.model]; exact hi.mono fun _ h => h.le
  filter_upwards [hi,hd.filter_mono nhdsWithin_le_nhds,
    hT.eventually (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))] with t hpos ht htar
  have hy : c t ∈ interior (range I8) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos
  have hgeo := H t ht (interior_subset hy)
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hy)] at hgeo
  refine ⟨htar,chart_interior ((extChartAt I8 (p:M)).map_target htar) ?_,hgeo⟩
  rw [(extChartAt I8 (p:M)).right_inv htar]
  exact hy

end BoundaryArea.LC
end
end

/-! ## ChartGeodesic -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 给出 M 中的曲线，要求在每一张含当前点的首选图中满足测地线方程。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q : M} {c v : ℝ → E} {t : ℝ}

def InCharts (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (f : ℝ → M) (V : ∀ t, TangentSpace I (f t)) (t : ℝ) : Prop :=
  ∀ q : M, f t ∈ (extChartAt I q).source →
    GeodesicAt (metricIn I q) (extChartAt I q ∘ f)
      (fun s => (trivAt I q).continuousLinearMapAt ℝ (f s) (V s)) t

theorem geodesic_in_charts (hy : c t ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm (c t) ∈ I.interior M) (hg : GeodesicAt (metricIn I p) c v t) :
    InCharts I ((extChartAt I p).symm ∘ c)
      (fun s => liftAt I p ((extChartAt I p).symm (c s)) (v s)) t := by
  haveI := FiniteDimensional.complete ℝ E
  intro q hq
  let x := (extChartAt I p).symm (c t)
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq' : x ∈ (extChartAt I q).source := hq
  have hx : extChartAt I p x = c t := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  have hpull := chart_pulls hp hq' hn
  have ht := (change_smooth hp hq').contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  have ha := metric_on_chart hp hn
  have hb := metric_on_chart hq' (interior_chart hq' hi)
  rw [hx] at hpull ht ha hn
  have hk : MetricAt (metricIn I q) (T (c t)) := hb
  have he := hpull.geodesic ha hk (ht.of_le (by norm_num)) hg
  let f := (extChartAt I p).symm ∘ c
  let W := fun s => (trivAt I q).continuousLinearMapAt ℝ (f s) (liftAt I p (f s) (v s))
  have hct : Tendsto c (𝓝 t) (𝓝[range I] (c t)) := by
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hn)]
    exact hg.1.continuousAt
  have hft : Tendsto f (𝓝 t) (𝓝 x) := by
    have hl : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range' hp).le
    rw [hx] at hl
    exact hl.comp hct
  have hW : W =ᶠ[𝓝 t] fun s => fderiv ℝ T (c s) (v s) := by
    filter_upwards [hct (extChartAt_target_mem_nhdsWithin_of_mem hy),
      hg.1.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hn),
      hft (extChartAt_source_mem_nhds' hq')] with s hs hsi hsq
    have h₁ : f s ∈ (extChartAt I p).source := (extChartAt I p).map_target hs
    have h₂ : f s ∈ (extChartAt I q).source := hsq
    have h₃ : f s ∈ (trivAt I q).baseSet := by
      change f s ∈ (chartAt H q).source
      rwa [← extChartAt_source I]
    have h₄ : extChartAt I p (f s) = c s := (extChartAt I p).right_inv hs
    have h₅ := hasFDerivWithinAt_tangentCoordChange ⟨h₁,h₂⟩
    rw [h₄] at h₅
    have h₆ := (h₅.hasFDerivAt (mem_interior_iff_mem_nhds.mp hsi)).fderiv
    unfold W T
    rw [h₆,← lift_change h₁ h₂]
    exact (trivAt I q).continuousLinearMapAt_symmL (R:=ℝ) h₃ _
  have h₀ := hW.eq_of_nhds
  change GeodesicAt (metricIn I q) (T ∘ c) W t
  refine ⟨?_,?_⟩
  · rw [h₀]; exact he.1
  · rw [h₀]
    exact he.2.congr_of_eventuallyEq hW

end BoundaryArea.LC
end
end

/-! ## ManifoldGeodesic -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从内点或向内的边界初值构造 M 中的曲线。初速度在首选图内核对，
正时间的测地线方程在每个含当前点的图中成立。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun x : M => TangentSpace I8 x)]
    [IsContMDiffRiemannianBundle I8 2 (Space 8) (fun x : M => TangentSpace I8 x)]

theorem manifold_inward (p : (I8).boundary M) (w : TangentSpace I8 (p:M))
    (hw : inner ℝ (height8.normal (p:M)) w < 0) :
    ∃ (f : ℝ → M) (V : ∀ t, TangentSpace I8 (f t)), f 0 = (p:M) ∧
      (trivAt I8 (p:M)).continuousLinearMapAt ℝ (f 0) (V 0) = coframe I8 (p:M) w ∧
      HasDerivWithinAt (extChartAt I8 (p:M) ∘ f) (coframe I8 (p:M) w) (Ioi 0) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ (I8).interior M ∧ InCharts I8 f V t := by
  obtain ⟨c,v,hc,hv,hd,_,h⟩ := inward_geodesic p w hw
  let f := (extChartAt I8 (p:M)).symm ∘ c
  let V := fun t => liftAt I8 (p:M) (f t) (v t)
  have hf : f 0 = (p:M) := by
    rw [show f 0 = (extChartAt I8 (p:M)).symm (c 0) from rfl,hc,
      (extChartAt I8 (p:M)).left_inv (mem_extChartAt_source _)]
  refine ⟨f,V,hf,?_,?_,?_⟩
  · have h₀ : f 0 ∈ (trivAt I8 (p:M)).baseSet := by
      rw [hf]; exact FiberBundle.mem_baseSet_trivializationAt _ _ _
    exact ((trivAt I8 (p:M)).continuousLinearMapAt_symmL (R:=ℝ) h₀ (v 0)).trans hv
  · apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · exact h.mono fun t ht => (extChartAt I8 (p:M)).right_inv ht.1
    · rw [Function.comp_apply,hf,hc]
  · exact h.mono fun _ ht => ⟨ht.2.1,geodesic_in_charts ht.1 ht.2.1 ht.2.2⟩

theorem manifold_interior {p : M} (hp : p ∈ (I8).interior M) (w : TangentSpace I8 p) :
    ∃ (f : ℝ → M) (V : ∀ t, TangentSpace I8 (f t)), f 0 = p ∧
      (trivAt I8 p).continuousLinearMapAt ℝ (f 0) (V 0) = coframe I8 p w ∧
      ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ (I8).interior M ∧ InCharts I8 f V t := by
  obtain ⟨c,v,hc,hv,ε,hε,hs⟩ := local_geodesic I8 hp w
  let f := (extChartAt I8 p).symm ∘ c
  let V := fun t => liftAt I8 p (f t) (v t)
  have hf : f 0 = p := by
    rw [show f 0 = (extChartAt I8 p).symm (c 0) from rfl,hc,
      (extChartAt I8 p).left_inv (mem_extChartAt_source _)]
  refine ⟨f,V,hf,?_,?_⟩
  · have h₀ : f 0 ∈ (trivAt I8 p).baseSet := by
      rw [hf]; exact FiberBundle.mem_baseSet_trivializationAt _ _ _
    exact ((trivAt I8 p).continuousLinearMapAt_symmL (R:=ℝ) h₀ (v 0)).trans hv
  · have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε,hε⟩
    have hi : c 0 ∈ interior (range I8) := by rw [hc]; exact hp
    have ht := (hs 0 h₀).1.1.continuousAt
    filter_upwards [Ioo_mem_nhds h₀.1 h₀.2,ht.preimage_mem_nhds (isOpen_interior.mem_nhds hi)]
      with t h₁ h₂
    obtain ⟨hg,_,hy⟩ := hs t h₁
    have hh : f t ∈ (I8).interior M := by
      apply chart_interior ((extChartAt I8 p).map_target hy)
      rw [(extChartAt I8 p).right_inv hy]
      exact h₂
    exact ⟨hh,geodesic_in_charts hy hh hg⟩

end BoundaryArea.LC
end
end

/-! ## ManifoldVelocity -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 测地线在真实切空间中的速度及速度平方的导数。 -/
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
    {f : ℝ → M} {V : ∀ t, TangentSpace I (f t)} {t : ℝ}

theorem InCharts.velocity (h : InCharts I f V t) (hc : ContinuousAt f t) :
    MDifferentiableAt 𝓘(ℝ,ℝ) I f t ∧
      mfderiv 𝓘(ℝ,ℝ) I f t (show TangentSpace 𝓘(ℝ,ℝ) t from (1:ℝ)) = V t := by
  have hd := (h (f t) (mem_extChartAt_source _)).1
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) I f t :=
    (mdifferentiableAt_iff _ _).mpr ⟨hc,hd.differentiableAt.differentiableWithinAt⟩
  refine ⟨hm,?_⟩
  rw [mfderiv,if_pos hm]
  change fderivWithin ℝ (extChartAt I (f t) ∘ f) (range (𝓘(ℝ,ℝ))) t (1:ℝ) = (show E from V t)
  have he := center_vector (V t)
  rw [coframe,Trivialization.coe_continuousLinearEquivAt_eq] at he
  rw [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  exact hd.deriv.trans he

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)]

theorem InCharts.speed (h : InCharts I f V t) (hc : ContinuousAt f t)
    (hi : f t ∈ I.interior M) :
    HasDerivAt (fun s => inner ℝ (V s) (V s)) 0 t := by
  have hp : f t ∈ (extChartAt I (f t)).source := mem_extChartAt_source _
  have hd := (h (f t) hp).speed_deriv (metric_on_chart hp hi)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I) (f t))] with s hs
  have hu : f s ∈ (trivAt I (f t)).baseSet := by
    change f s ∈ (chartAt H (f t)).source
    rwa [← extChartAt_source I]
  have he := (trivAt I (f t)).symmL_continuousLinearMapAt (R:=ℝ) hu (V s)
  simp only [Function.comp_apply,metricIn,(extChartAt I (f t)).left_inv hs,
    metricAtPoint_apply,liftAt,he]

end BoundaryArea.LC
end
end

/-! ## ChartTravel -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 曲线在任意固定图中的速度平方，以及基于坐标的长度上界。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}


theorem chart_norm {q : M} (h : q ∈ (extChartAt I p).source) (v : TangentSpace I q) :
    let y := extChartAt I p q
    let w : E := mfderiv I 𝓘(ℝ,E) (extChartAt I p) q v
    metricIn I p y w w = ‖v‖^2 := by
  have hm : q ∈ (trivAt I p).baseSet := by
    change q ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have hh := (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) hm v
  dsimp only
  have he : liftAt I p q (mfderiv I 𝓘(ℝ,E) (extChartAt I p) q v) = v :=
    (congrArg (liftAt I p q) (chart_push h v)).trans hh
  rw [metricIn,(extChartAt I p).left_inv h,metricAtPoint_apply,he,real_inner_self_eq_norm_sq]

theorem chart_velocity {c : ℝ → M} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ) I c t)
    (hp : c t ∈ (extChartAt I p).source) :
    let z := extChartAt I p ∘ c
    metricIn I p (z t) (deriv z t) (deriv z t) = ‖mfderiv 𝓘(ℝ) I c t 1‖^2 := by
  have he := mfderiv_comp t (mdifferentiableAt_extChartAt (I:=I) (x:=p)
    (show c t ∈ (chartAt H p).source by rwa [← extChartAt_source I])) hc
  rw [mfderiv_eq_fderiv] at he
  have hh : deriv (extChartAt I p ∘ c) t =
      (show E from mfderiv I 𝓘(ℝ,E) (extChartAt I p) (c t) (mfderiv 𝓘(ℝ) I c t 1)) := by
    rw [← fderiv_deriv,he]
    rfl
  dsimp only
  rw [hh]
  exact chart_norm hp _

variable [IsRiemannianManifold I M]

theorem travel_bound {z : ℝ → E} {D : ℝ} (hD : 0 ≤ D)
    (hc : ContDiffOn ℝ 1 z (Icc 0 1)) (ht : MapsTo z (Icc 0 1) (extChartAt I p).target)
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, metricIn I p (z t) (deriv z t) (deriv z t) ≤ D^2) :
    dist ((extChartAt I p).symm (z 0)) ((extChartAt I p).symm (z 1)) ≤ D := by
  let φ := extChartAt I p
  let c := φ.symm ∘ z
  have hd : ContMDiffOn 𝓘(ℝ) I 1 c (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.mpr hc) ht
  have hb (t) (h : t ∈ Ioo (0:ℝ) 1) : ‖mfderiv 𝓘(ℝ) I c t 1‖ ≤ D := by
    have hn := Icc_mem_nhds h.1 h.2
    have hf := (hd.contMDiffAt hn).mdifferentiableAt le_rfl
    have hp : c t ∈ φ.source := φ.map_target (ht (Ioo_subset_Icc_self h))
    have he : extChartAt I p ∘ c =ᶠ[𝓝 t] z := by
      filter_upwards [hn] with s hs
      exact φ.right_inv (ht hs)
    have hh := chart_velocity hf hp
    dsimp only at hh
    rw [he.eq_of_nhds,he.deriv_eq] at hh
    exact le_of_sq_le_sq (hh ▸ hv t h) hD
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  rw [← edist_dist,IsRiemannianManifold.out (I:=I)]
  refine le_trans (riemannianEDist_le_pathELength hd rfl rfl zero_le_one) ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, ENNReal.ofReal D := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t h
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hb t h)
    _ = _ := by simp [Real.volume_Ioo]

end BoundaryArea.LC
end
end

/-! ## ActualVelocity -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 用曲线自身的流形微分作为速度，消除外给的速度场。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q : M} {c v : ℝ → E} {t : ℝ}


omit [FiniteDimensional ℝ E] in
theorem GeodesicAt.transfer {g : E → Form E} {a b : ℝ → E}
    (h : GeodesicAt g c v t) (ha : a =ᶠ[𝓝 t] c) (hb : b =ᶠ[𝓝 t] v) :
    GeodesicAt g a b t := by
  unfold GeodesicAt
  rw [ha.eq_of_nhds,hb.eq_of_nhds]
  exact ⟨h.1.congr_of_eventuallyEq ha,h.2.congr_of_eventuallyEq hb⟩

theorem actual_velocity {γ : ℝ → M}
    (h : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ (extChartAt I p).source ∧
      γ s ∈ I.interior M ∧ extChartAt I p (γ s) = c s ∧ GeodesicAt (metricIn I p) c v s)
    (hu : metricIn I p (c t) (v t) (v t) = 1) :
    InCharts I γ (fun s => mfderiv 𝓘(ℝ) I γ s 1) t ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ ‖mfderiv 𝓘(ℝ) I γ t 1‖^2 = 1 := by
  let φ := extChartAt I p
  let W := fun s => liftAt I p (γ s) (v s)
  have he : γ =ᶠ[𝓝 t] φ.symm ∘ c := by
    filter_upwards [h] with s hs
    exact (φ.left_inv hs.2.1).symm.trans (congrArg φ.symm hs.2.2.2.1)
  have hw : ∀ᶠ s in 𝓝 t, InCharts I γ W s := by
    filter_upwards [h,eventually_eventually_nhds.mpr he] with s hs he'
    change γ =ᶠ[𝓝 s] φ.symm ∘ c at he'
    have hy : c s ∈ φ.target := by rw [← hs.2.2.2.1]; exact φ.map_source hs.2.1
    have hi : φ.symm (c s) ∈ I.interior M := by
      have hh : γ s = φ.symm (c s) := he'.eq_of_nhds
      rw [← hh]; exact hs.2.2.1
    intro q hq
    have hg := geodesic_in_charts hy hi hs.2.2.2.2 q (he'.eq_of_nhds ▸ hq)
    let T := fun (b : ℝ) (x : M) => (trivAt I q).continuousLinearMapAt ℝ x
      (liftAt I p x (v b))
    have ha : (extChartAt I q ∘ γ) =ᶠ[𝓝 s] extChartAt I q ∘ (φ.symm ∘ c) :=
      he'.fun_comp (extChartAt I q)
    have hb : (fun b => T b (γ b)) =ᶠ[𝓝 s] fun b => T b (φ.symm (c b)) :=
      he'.mono fun b hb' => congrArg (T b) hb'
    change GeodesicAt (metricIn I q) (extChartAt I q ∘ γ) (fun b => T b (γ b)) s
    exact hg.transfer ha hb
  have hv : ∀ᶠ s in 𝓝 t, mfderiv 𝓘(ℝ) I γ s 1 = W s := by
    filter_upwards [h,hw] with s hs hs'
    exact (hs'.velocity hs.1).2
  obtain ⟨hc,hp,_,heq,hg⟩ := h.self_of_nhds
  have hd := (hw.self_of_nhds.velocity hc).1
  refine ⟨?_,hd,?_⟩
  · intro q hq
    have hb : (fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (mfderiv 𝓘(ℝ) I γ s 1))
        =ᶠ[𝓝 t] fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (W s) :=
      hv.mono fun s hs => congrArg _ hs
    have hh := hw.self_of_nhds q hq
    exact hh.transfer EventuallyEq.rfl hb
  · have ha : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] c := h.mono fun _ hs => hs.2.2.2.1
    have hh := chart_velocity hd hp
    dsimp only at hh
    rw [← hh,(hg.1.congr_of_eventuallyEq ha).deriv,Function.comp_apply,heq,hu]

end BoundaryArea.LC
end
end

/-! ## ChartIVP -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 任意参考时刻的局部初值唯一性及时间平移。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {c v a b : ℝ → E} {t : ℝ}

theorem GeodesicAt.phase (h : GeodesicAt g c v t) :
    HasDerivAt (fun s => (c s,v s)) (spray g (c t,v t)) t :=
  h.1.prodMk h.2

theorem GeodesicAt.move {s u : ℝ} (h : GeodesicAt g c v (s-u)) :
    GeodesicAt g (fun r => c (r-u)) (fun r => v (r-u)) s := by
  have hd := (hasDerivAt_id' s).sub_const u
  exact ⟨by simpa only [one_smul] using h.1.scomp s hd,
    by simpa only [one_smul] using h.2.scomp s hd⟩

theorem GeodesicAt.scale {s u : ℝ} (h : GeodesicAt g c v (s*u)) :
    GeodesicAt g (fun r => c (r*u)) (fun r => u • v (r*u)) s := by
  have hd : HasDerivAt (fun r => r*u) u s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const u
  refine ⟨h.1.scomp s hd,?_⟩
  have hh := (h.2.scomp s hd).const_smul u
  simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_neg] using hh

theorem chart_ivp [FiniteDimensional ℝ E] (hg : MetricAt g (c t))
    (hc : ∀ᶠ s in 𝓝 t, GeodesicAt g c v s)
    (ha : ∀ᶠ s in 𝓝 t, GeodesicAt g a b s)
    (he : c t = a t) (hf : v t = b t) : c =ᶠ[𝓝 t] a := by
  let P := fun s : ℝ => (c (s+t),v (s+t))
  let Q := fun s : ℝ => (a (s+t),b (s+t))
  have hu : Tendsto (fun s : ℝ => s+t) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_id.add (continuous_const (y:=t))).tendsto (0:ℝ)
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt P (spray g (P s)) s := by
    filter_upwards [hu.eventually hc] with s hs
    simpa only [one_smul] using hs.phase.scomp s ((hasDerivAt_id' s).add_const t)
  have hq : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt Q (spray g (Q s)) s := by
    filter_upwards [hu.eventually ha] with s hs
    simpa only [one_smul] using hs.phase.scomp s ((hasDerivAt_id' s).add_const t)
  have hm := hg.local_unique (v t) P Q (by simp [P]) (by simp [Q,he,hf]) hp hq
  have hv : Tendsto (fun s => s-t) (𝓝 t) (𝓝 (0:ℝ)) := by
    simpa using (continuous_id.sub (continuous_const (y:=t))).tendsto t
  filter_upwards [hv.eventually hm] with s hs
  simpa only [P,Q,sub_add_cancel] using congrArg Prod.fst hs

end BoundaryArea.LC
end
end

/-! ## ShortChord -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 边界点两个严格向内的向量不可能反向，因此短弦严格节省长度。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}


theorem inward_gap {G : Form E} (hp : Positive G) {v w : E} {h : E →L[ℝ] ℝ}
    (hv : 0 < h v) (hw : 0 < h w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : G v v = a^2) (hf : G w w = b^2) :
    G (w-v) (w-v) < (a+b)^2 := by
  have hn : b • v + a • w ≠ 0 := by
    intro hh
    have ht := congrArg h hh
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at ht
    exact (add_pos (mul_pos hb hv) (mul_pos ha hw)).ne' ht
  have hz := hp.pos _ hn
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hp.symm w v,he,hf] at hz
  have ht : 0 < a*b + G v w := by
    suffices 0 < (2*a*b) * (a*b + G v w) from pos_of_mul_pos_right this (by positivity)
    nlinarith only [hz]
  simp only [map_sub,ContinuousLinearMap.sub_apply,hp.symm w v,he,hf]
  linarith only [ht]

variable [IsRiemannianManifold I M]

theorem chord_bound {g : E → Form E} (he : EqOn g (metricIn I p) (range I))
    (hc : ContinuousAt g (extChartAt I p p)) {A B : ℝ → E} {v w : E}
    (ha : HasDerivAt A v 0) (hb : HasDerivAt B w 0)
    (h₀ : A 0 = extChartAt I p p) (h₁ : B 0 = extChartAt I p p)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), A t ∈ range I ∧ B t ∈ range I)
    {R : ℝ} (hR : 0 < R) (hgap : g (extChartAt I p p) (w-v) (w-v) < R^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dist ((extChartAt I p).symm (A t)) ((extChartAt I p).symm (B t)) ≤ t * R := by
  let x := extChartAt I p p
  have ht : ∀ᶠ z in 𝓝 x, z ∈ range I → z ∈ (extChartAt I p).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hc' : ContinuousAt (fun z : E × E => g z.1) (x,w-v) :=
    hc.tendsto.comp (continuous_fst.tendsto (x,w-v))
  have hf : ContinuousAt (fun z : E × E => g z.1 z.2 z.2) (x,w-v) :=
    (hc'.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  obtain ⟨r,hr',hm⟩ := eventually_nhds_iff_ball.mp
    ((hf.eventually (eventually_lt_nhds hgap)).and (continuousAt_fst.eventually ht))
  have hu : Tendsto (fun t : ℝ => t⁻¹ • (B t - A t)) (𝓝[>] 0) (𝓝 (w-v)) := by
    simpa only [zero_add,h₀,h₁,sub_self,sub_zero] using (hb.fun_sub ha).tendsto_slope_zero_right
  have hA : Tendsto A (𝓝[>] 0) (𝓝 x) := by rw [show x = _ from h₀.symm]; exact ha.continuousAt.continuousWithinAt
  have hB : Tendsto B (𝓝[>] 0) (𝓝 x) := by rw [show x = _ from h₁.symm]; exact hb.continuousAt.continuousWithinAt
  filter_upwards [hr,self_mem_nhdsWithin,hA (ball_mem_nhds _ hr'),hB (ball_mem_nhds _ hr'),
    hu (ball_mem_nhds _ hr')] with t ht' hp h₁' h₂' h₃'
  have hp' : 0 < t := hp
  let l := fun s : ℝ => A t + s • (B t - A t)
  have hL (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : l s ∈ ball x r ∩ range I := by
    have hh := ((convex_ball x r).inter I.convex_range)
      (show A t ∈ _ from ⟨h₁',ht'.1⟩) (show B t ∈ _ from ⟨h₂',ht'.2⟩)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have h : (1-s) • A t + s • B t = l s := by
      unfold l
      rw [sub_smul,one_smul,smul_sub]; abel
    rwa [h] at hh
  have H (s) (hs : s ∈ Icc (0:ℝ) 1) := hm (l s,t⁻¹ • (B t - A t)) (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨(hL s hs).1,h₃'⟩)
  have hd : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hm' : MapsTo l (Icc 0 1) (extChartAt I p).target := fun s hs => (H s hs).2 (hL s hs).2
  have hx : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I p (l s) (deriv l s) (deriv l s) ≤ (t*R)^2 := by
    intro s hs
    have hh : deriv l s = t • (t⁻¹ • (B t - A t)) := by
      rw [smul_inv_smul₀ hp'.ne']
      simpa [l] using (((hasDerivAt_id' s).smul_const (B t - A t)).const_add (A t)).deriv
    have hscale (z : E) : g (l s) (t • z) (t • z) = t^2 * g (l s) z z := by
      rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    rw [hh,← he (hL s (Ioo_subset_Icc_self hs)).2,hscale,mul_pow]
    exact mul_le_mul_of_nonneg_left (H s (Ioo_subset_Icc_self hs)).1.le (sq_nonneg _)
  simpa [l] using travel_bound (mul_pos hp' hR).le hd.contDiffOn hm' hx

end BoundaryArea.LC
end
end

/-! ## Opposite -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 两段径向线若首尾相接仍为距离线，则在接点的射出速度恰好相反。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))


theorem opposite (he : EqOn g (metricIn I p) (range I)) {v w : E}
    (hv : g (extChartAt I p p) v v = 1) (hw : g (extChartAt I p p) w w = 1)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I ∧
      dist ((extChartAt I p).symm (radial d.e v t)) ((extChartAt I p).symm (radial d.e w t))
        = 2*t) : w = -v := by
  let x := extChartAt I p p
  by_contra hn
  have hp : 0 < g x (w+v) (w+v) := d.metric.pos.pos _ (by
    intro h; exact hn (eq_neg_of_add_eq_zero_left h))
  have hgap : g x (w-v) (w-v) < (2:ℝ)^2 := by
    unfold x at hp ⊢
    simp only [map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      hv,hw] at hp ⊢
    linarith
  have hd := d.metric.pos.nonneg (w-v)
  obtain ⟨R,hR,hR'⟩ := exists_between ((Real.sqrt_lt hd (by norm_num : (0:ℝ) ≤ 2)).mpr hgap)
  have h₀ := (Real.sqrt_nonneg _).trans_lt hR
  have hder (b : E) : HasDerivAt (radial d.e b) b 0 := by
    have hu : HasFDerivAt d.e (ContinuousLinearMap.id ℝ E) ((0:ℝ) • b) := by
      rw [zero_smul]
      exact d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
    have hb : HasDerivAt (fun s : ℝ => s • b) b 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const b
    exact hu.comp_hasDerivAt 0 hb
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I :=
    hs.mono fun _ h => ⟨h.1,h.2.1⟩
  have hc := chord_bound he d.metric.smooth.continuousAt (hder v) (hder w)
    (by rw [radial,zero_smul,d.germ.origin]) (by rw [radial,zero_smul,d.germ.origin]) h₁ h₀ ((Real.sqrt_lt hd h₀.le).mp hR)
  obtain ⟨t,ht,ha,hb⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hs.and hc)).exists
  rw [ha.2.2,mul_comm] at hb
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_left hR' ht)

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## GaugePath -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 在同一个邻域里，一切微分范数不超过一的实值函数同时给出距离下界。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

def Gauge (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (p : M) (D : Set M) (F : E → ℝ) : Prop :=
  ∀ q ∈ D, ContDiffAt ℝ 1 F (extChartAt I p q) ∧ ∀ u : E,
    (fderiv ℝ F (extChartAt I p q) u)^2 ≤ metricIn I p (extChartAt I p q) u u

theorem gauge_path {D : Set M} {F : E → ℝ} (h : Gauge I p D F) {γ : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) (hd : MapsTo γ (Icc 0 1) D)
    (hp : D ⊆ (extChartAt I p).source) :
    ‖F (extChartAt I p (γ 1)) - F (extChartAt I p (γ 0))‖ₑ ≤ pathELength I γ 0 1 := by
  let z := extChartAt I p ∘ γ
  have hz : ContDiffOn ℝ 1 z (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    apply ContMDiffOn.comp (I':=I) (t:=(chartAt H p).source) contMDiffOn_extChartAt hc
    rw [← extChartAt_source I]
    exact fun _ ht => hp (hd ht)
  have hF : ContDiffOn ℝ 1 (F ∘ z) (Icc 0 1) := by
    intro s hs
    exact (h _ (hd hs)).1.comp_contDiffWithinAt s (hz s hs)
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF zero_le_one).trans
  rw [← restrict_Ioo_eq_restrict_Icc,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hh := Icc_mem_nhds ht.1 ht.2
  have hm := (hc.contMDiffAt hh).mdifferentiableAt le_rfl
  have ht' := hd (Ioo_subset_Icc_self ht)
  have he := chart_velocity hm (hp ht')
  have hv := (h _ ht').2 (deriv z t)
  have ha : HasDerivAt (F ∘ z) (fderiv ℝ F (z t) (deriv z t)) t :=
    ((h _ ht').1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t
      ((hz.contDiffAt hh).differentiableAt le_rfl).hasDerivAt
  rw [ha.deriv,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  exact hv.trans_eq he

theorem gauges_near [IsRiemannianManifold I M] {D : Set M} (hD : D ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, ∀ F, Gauge I p D F →
      F (extChartAt I p q) - F (extChartAt I p p) ≤ dist p q := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hD (extChartAt_source_mem_nhds (I:=I) p))
  filter_upwards [ball_mem_nhds p hr] with q hq
  intro F hf
  have hq' : dist p q < r := by rw [dist_comm]; exact hq
  by_contra! hbad
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hq' hbad)
  have h₀ := dist_nonneg.trans_lt hR
  have he : riemannianEDist I p q < ENNReal.ofReal R := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff h₀).mpr hR
  obtain ⟨γ,ha,hb',hc,hL⟩ := exists_lt_of_riemannianEDist_lt he
  let V := D ∩ (extChartAt I p).source
  have ht : MapsTo γ (Icc 0 1) V := by
    intro t h
    apply hb
    rw [mem_ball,dist_comm]
    have hl := riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc_right h.2))
      ha (rfl : γ t = γ t) h.1
    rw [← IsRiemannianManifold.out,edist_dist] at hl
    have hh : pathELength I γ 0 t ≤ pathELength I γ 0 1 := by gcongr; exact h.2
    exact ((ENNReal.ofReal_lt_ofReal_iff h₀).mp ((hl.trans hh).trans_lt hL)).trans
      (hR'.trans_le (min_le_left _ _))
  have hm := (gauge_path (D:=V) (F:=F) (I:=I) (p:=p) (fun x hx => hf x hx.1) hc ht
    inter_subset_right).trans_lt hL
  rw [ha,hb',← ofReal_norm_eq_enorm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff h₀] at hm
  exact (lt_irrefl R) ((hR'.trans_le (min_le_right _ _)).trans ((le_abs_self _).trans_lt hm))

end BoundaryArea.LC
end
end

/-! ## MovingLower -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 固定图的任意中心点处的距离下界，以便沿给定的最短路移动中心。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

theorem gauges_from [IsRiemannianManifold I M] {o : M}
    (ho : o ∈ (extChartAt I p).source) {D : Set M} (hD : D ∈ 𝓝 o) :
    ∀ᶠ q in 𝓝 o, ∀ F, Gauge I p D F →
      F (extChartAt I p q) - F (extChartAt I p o) ≤ dist o q := by
  have ht' : (extChartAt I p).source ∈ 𝓝 o := by
    rw [extChartAt_source] at ho ⊢
    exact (chartAt H p).open_source.mem_nhds ho
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hD ht')
  filter_upwards [ball_mem_nhds o hr] with q hq
  intro F hf
  have hq' : dist o q < r := by rw [dist_comm]; exact hq
  by_contra! hbad
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hq' hbad)
  have h₀ := dist_nonneg.trans_lt hR
  have he : riemannianEDist I o q < ENNReal.ofReal R := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff h₀).mpr hR
  obtain ⟨γ,ha,hb',hc,hL⟩ := exists_lt_of_riemannianEDist_lt he
  let V := D ∩ (extChartAt I p).source
  have ht : MapsTo γ (Icc 0 1) V := by
    intro t h
    apply hb
    rw [mem_ball,dist_comm]
    have hl := riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc_right h.2))
      ha (rfl : γ t = γ t) h.1
    rw [← IsRiemannianManifold.out,edist_dist] at hl
    have hh : pathELength I γ 0 t ≤ pathELength I γ 0 1 := by gcongr; exact h.2
    exact ((ENNReal.ofReal_lt_ofReal_iff h₀).mp ((hl.trans hh).trans_lt hL)).trans
      (hR'.trans_le (min_le_left _ _))
  have hm := (gauge_path (D:=V) (F:=F) (I:=I) (p:=p) (fun x hx => hf x hx.1) hc ht
    inter_subset_right).trans_lt hL
  rw [ha,hb',← ofReal_norm_eq_enorm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff h₀] at hm
  exact (lt_irrefl R) ((hR'.trans_le (min_le_right _ _)).trans ((le_abs_self _).trans_lt hm))

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable {o : M} (d : NormalDisk g (extChartAt I p o))

theorem moving_lower (ho : o ∈ (extChartAt I p).source) (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 o, let v := d.e.symm (extChartAt I p q); Real.sqrt (g (extChartAt I p o) v v) ≤ dist o q := by
  let x := extChartAt I p o
  let A := fun ε => softNorm (g x) d.e.symm ε
  let D := {q | ∀ ε : ℝ, 0 < ε → ContDiffAt ℝ 1 (A ε) (extChartAt I p q) ∧
    ∀ b, (fderiv ℝ (A ε) (extChartAt I p q) b)^2 ≤
      metricIn I p (extChartAt I p q) b b}
  have hD : D ∈ 𝓝 o := by
    have ht : ContinuousAt (extChartAt I p) o := continuousAt_extChartAt' ho
    filter_upwards [ht.eventually d.gradient] with q hq
    intro ε hε
    have hh := hq ε hε
    rw [he (show extChartAt I p q ∈ range I from mem_range_self _)] at hh
    exact hh
  filter_upwards [gauges_from ho hD] with q hq
  let v := d.e.symm (extChartAt I p q)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Real.sqrt (g x v v + ε) - Real.sqrt ε ≤ dist o q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : Gauge I p D (A ε) := fun _ h => h ε hε
    have hv := hq _ hu
    change Real.sqrt (g x v v + ε) - Real.sqrt (g x (d.e.symm x) (d.e.symm x) + ε) ≤ _ at hv
    have hz : d.e.symm x = 0 := d.center
    simpa only [hz,map_zero,ContinuousLinearMap.zero_apply,zero_add] using hv
  have ht : Continuous (fun ε => Real.sqrt (g x v v + ε) - Real.sqrt ε) :=
    (continuous_const.add continuous_id).sqrt.sub continuous_id.sqrt
  have hl := le_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) hh
  simpa only [add_zero,Real.sqrt_zero,sub_zero] using hl

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## MetricTangent -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 达到单位增速的光滑函数确定任意单位速距离线在图中的导数。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}


theorem metric_tangent (he : EqOn g (metricIn I p) (range I))
    {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ (extChartAt I p).source)
    (hg : MetricAt g (extChartAt I p (γ t))) (hd : ContDiffAt ℝ 3 g (extChartAt I p (γ t)))
    {F : E → ℝ} {v : E}
    (hv : g (extChartAt I p (γ t)) v v = 1)
    (hf : HasFDerivAt F (g (extChartAt I p (γ t)) v) (extChartAt I p (γ t)))
    (hc : ContinuousAt γ t)
    (hs : ∀ᶠ s in 𝓝 t, F (extChartAt I p (γ s)) = s ∧ dist (γ t) (γ s) ≤ |s-t|) :
    HasDerivAt (extChartAt I p ∘ γ) v t := by
  let y := extChartAt I p (γ t)
  obtain ⟨d⟩ := normal_disk hg hd
  let u := d.e.symm ∘ (extChartAt I p ∘ γ)
  have hu : ContinuousAt u t :=
    (d.inverse.continuousAt.comp (continuousAt_extChartAt' ht)).comp hc
  have h₀ : u t = 0 := d.center
  have h₁ : HasFDerivAt d.e (ContinuousLinearMap.id ℝ E) 0 :=
    d.germ.derivative hg (d.smooth.differentiableAt (by norm_num))
  have hf' : HasFDerivAt (F ∘ d.e) (g y v) 0 := by
    have ha : HasFDerivAt F (g y v) (d.e 0) := by rw [d.germ.origin]; exact hf
    exact ha.comp 0 h₁
  have hi : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] d.e ∘ u := by
    filter_upwards [((continuousAt_extChartAt' ht).comp hc).eventually d.inverse_eq] with s h
    exact h.symm
  have h₂ : HasDerivAt u v t := by
    apply unit_tangent hg.pos hv hf' hu h₀
    filter_upwards [hs,hi,hc.eventually (d.moving_lower ht he)] with s h h' hm
    change Real.sqrt (g y (u s) (u s)) ≤ dist (γ t) (γ s) at hm
    refine ⟨(congrArg F h'.symm).trans h.1,?_⟩
    rw [← sq_abs (s-t),← Real.sq_sqrt (hg.pos.nonneg (u s))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm.trans h.2) 2
  rw [← h₀] at h₁
  exact (h₁.comp_hasDerivAt t h₂).congr_of_eventuallyEq hi

end BoundaryArea.LC
end
end

/-! ## LogSegment -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 单位速的度量最短线在正规图中是线段。无须预设可微性或内点性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))


theorem log_segment (he : EqOn g (metricIn I p) (range I))
    (hd : ContDiffAt ℝ 3 g (extChartAt I p p))
    (hdist : ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q);
      dist p q = Real.sqrt (g (extChartAt I p p) v v)) :
    ∃ r : ℝ, 0 < r ∧ ∀ l ∈ Ioc 0 r, ∀ γ : ℝ → M, γ 0 = p →
      (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (γ s) (γ t) = |s-t|) →
      ∃ w, g (extChartAt I p p) w w = 1 ∧ ∀ t ∈ Icc 0 l,
        γ t ∈ (extChartAt I p).source ∧ extChartAt I p (γ t) = d.e (t • w) ∧
          d.e.symm (extChartAt I p (γ t)) = t • w := by
  let φ := extChartAt I p
  let x := φ p
  have ht := (continuousAt_extChartAt (I:=I) p).tendsto
  have ha := ht.eventually (d.unit_gradient.and (d.metric.eventually.and
    ((hd.eventually (by simp)).and ((d.inverse.eventually (by simp)).and d.inverse_eq))))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp (ha.and
    (hdist.and (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I) p))))
  refine ⟨r/2,half_pos hr,?_⟩
  intro l hl γ h₀ hγ
  let z := φ ∘ γ
  let v := d.e.symm ∘ z
  have ho (s) (hs : s ∈ Icc 0 l) : dist p (γ s) = s := by
    have h := hγ 0 ⟨le_rfl,hl.1.le⟩ s hs
    rwa [h₀,zero_sub,abs_neg,abs_of_nonneg hs.1] at h
  have hb (s) (hs : s ∈ Icc 0 l) : γ s ∈ ball p r := by
    rw [mem_ball,dist_comm,ho s hs]
    exact (hs.2.trans hl.2).trans_lt (half_lt_self hr)
  have hc : ContinuousOn γ (Icc 0 l) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun t ht he' => ?_⟩
    rwa [hγ t ht s hs,← Real.dist_eq]
  have hv : ContinuousOn v (Icc 0 l) := fun s hs =>
    ((hh _ (hb s hs)).1.2.2.2.1.continuousAt.comp
      (continuousAt_extChartAt' (hh _ (hb s hs)).2.2)).comp_continuousWithinAt (hc s hs)
  have hu (s) (hs : s ∈ Icc 0 l) : Real.sqrt (g x (v s) (v s)) = s :=
    ((hh _ (hb s hs)).2.1).symm.trans (ho s hs)
  have hvel (t) (ht' : t ∈ Ioo 0 l) : HasDerivAt v (t⁻¹ • v t) t := by
    have hi := Ioo_subset_Icc_self ht'
    obtain ⟨⟨hgrad,hm,hreg,_⟩,_,hsrc⟩ := hh _ (hb t hi)
    have heq : g x (v t) (v t) = t^2 := by
      have hw : 0 ≤ g x (v t) (v t) := d.metric.pos.nonneg _
      simpa only [hu t hi] using (Real.sq_sqrt hw).symm
    obtain ⟨V,hV,hF,hD,hA⟩ := hgrad t ht'.1 heq
    have ht₀ := Icc_mem_nhds ht'.1 ht'.2
    have hdγ : HasDerivAt z V t := by
      apply metric_tangent (γ:=γ) he hsrc hm hreg hV hF (hc.continuousAt ht₀)
      filter_upwards [ht₀] with s hs
      refine ⟨?_,(hγ t hi s hs).trans_le (abs_sub_comm t s).le⟩
      unfold softNorm
      rw [add_zero]
      exact hu s hs
    exact (hD.comp_hasDerivAt t hdγ).congr_deriv hA
  refine ⟨l⁻¹ • v l,?_,?_⟩
  · have hw : 0 ≤ g x (v l) (v l) := d.metric.pos.nonneg _
    have hsq := Real.sq_sqrt hw
    rw [hu l ⟨hl.1.le,le_rfl⟩] at hsq
    rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← hsq]
    have hn := hl.1
    field_simp
  · intro t ht'
    have heq : v t = t • l⁻¹ • v l := by
      rw [smul_smul,← div_eq_mul_inv]
      exact log_linear hl.1 hv hvel t ht'
    have hi : d.e (v t) = φ (γ t) := (hh _ (hb t ht')).1.2.2.2.2
    exact ⟨(hh _ (hb t ht')).2.2,hi.symm.trans (congrArg d.e heq),heq⟩

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskLower -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 把高斯引理的微分估计积分，再让正则化参数趋于零。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem distance_lower (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q); Real.sqrt (g (extChartAt I p p) v v) ≤ dist p q := by
  let x := extChartAt I p p
  let A := fun ε => softNorm (g x) d.e.symm ε
  let D := {q | ∀ ε : ℝ, 0 < ε → ContDiffAt ℝ 1 (A ε) (extChartAt I p q) ∧
    ∀ b, (fderiv ℝ (A ε) (extChartAt I p q) b)^2 ≤
      metricIn I p (extChartAt I p q) b b}
  have hD : D ∈ 𝓝 p := by
    have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
    filter_upwards [ht.eventually d.gradient] with q hq
    intro ε hε
    have hh := hq ε hε
    rw [he (show extChartAt I p q ∈ range I from mem_range_self _)] at hh
    exact hh
  filter_upwards [gauges_near (I:=I) hD] with q hq
  let v := d.e.symm (extChartAt I p q)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Real.sqrt (g x v v + ε) - Real.sqrt ε ≤ dist p q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : Gauge I p D (A ε) := fun _ h => h ε hε
    have hv := hq _ hu
    change Real.sqrt (g x v v + ε) - Real.sqrt (g x (d.e.symm x) (d.e.symm x) + ε) ≤ _ at hv
    have hz : d.e.symm x = 0 := d.center
    simpa only [hz,map_zero,ContinuousLinearMap.zero_apply,zero_add] using hv
  have ht : Continuous (fun ε => Real.sqrt (g x v v + ε) - Real.sqrt ε) :=
    (continuous_const.add continuous_id).sqrt.sub continuous_id.sqrt
  have hl := le_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) hh
  simpa only [add_zero,Real.sqrt_zero,sub_zero] using hl

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskCost -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 足够短的径向线只要留在图中，在任意子段上的实际距离均由速度控制。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem subcost (he : EqOn g (metricIn I p) (range I))
    {v : E} (hv : GoodRay g d.e v)
    (ht : MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist ((extChartAt I p).symm (radial d.e v a)) ((extChartAt I p).symm (radial d.e v b))
      ≤ (b-a) * Real.sqrt (g (extChartAt I p p) v v) := by
  let c := radial d.e v
  let φ := extChartAt I p
  let l := fun t : ℝ => a + t * (b-a)
  have h₀ : l 0 = a := by simp [l]
  have h₁ : l 1 = b := by simp [l]
  have hn := sub_nonneg.mpr hab
  have hl : MapsTo l (Icc 0 1) (Icc 0 1) := by
    intro t h
    refine ⟨add_nonneg ha (mul_nonneg h.1 hn),?_⟩
    change a + t*(b-a) ≤ 1
    linarith only [mul_le_of_le_one_left hn h.2,hb]
  have hd : ContDiffOn ℝ 1 (c ∘ l) (Icc 0 1) := by
    intro t h
    have hc : ContDiffAt ℝ 1 l t := contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hs := ((hv _ (hl h)).1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
    exact (hs.comp t (hc.smul contDiffAt_const)).contDiffWithinAt
  have hm : ∀ t ∈ Ioo (0:ℝ) 1, metricIn I p ((c ∘ l) t) (deriv (c ∘ l) t) (deriv (c ∘ l) t) ≤
      ((b-a) * Real.sqrt (g (φ p) v v))^2 := by
    intro t h
    have h' := hl (Ioo_subset_Icc_self h)
    have hL : HasDerivAt l (b-a) t := by
      simpa [l] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    have heq : deriv (c ∘ l) t = (b-a) • radialV d.e v (l t) :=
      ((hv _ h').2.2.1.scomp t hL).deriv
    have ht' : c (l t) ∈ range I := extChartAt_target_subset_range (I:=I) p (ht h')
    rw [heq,Function.comp_apply,← he ht',map_smul,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_pow,Real.sq_sqrt (d.metric.pos.nonneg _)]
    unfold c
    rw [hv.speed d.germ d.metric h']
    exact le_of_eq (by ring)
  have h := travel_bound (I:=I) (p:=p) (mul_nonneg hn (Real.sqrt_nonneg _)) hd (ht.comp hl) hm
  simpa only [Function.comp_apply,h₀,h₁] using h

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskMin -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从单个边界点到各近点的短测地线。距离公式由上下界相合得到。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem distance_eq (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 p, ∀ v, d.e.symm (extChartAt I p q) = v →
      GoodRay g d.e v → MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target →
      dist p q = Real.sqrt (g (extChartAt I p p) v v) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist ((extChartAt I p).symm (radial d.e v t)) q ≤ (1-t) * dist p q := by
  have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
  filter_upwards [d.distance_lower he,extChartAt_source_mem_nhds (I:=I) p,
    ht.eventually d.inverse_eq] with q hq hp hh
  intro v hv hg hm
  have h₀ : (extChartAt I p).symm (radial d.e v 0) = p := by
    rw [(d.begins v).1,(extChartAt I p).left_inv (mem_extChartAt_source p)]
  have h₁ : (extChartAt I p).symm (radial d.e v 1) = q := by
    rw [radial,one_smul,← hv,hh,(extChartAt I p).left_inv hp]
  dsimp only at hq
  rw [hv] at hq
  have hu := d.subcost he hg hm le_rfl zero_le_one le_rfl
  rw [h₀,h₁,sub_zero,one_mul] at hu
  have hd := hu.antisymm hq
  refine ⟨hd,?_⟩
  intro t ht'
  have hc := d.subcost he hg hm ht'.1 ht'.2 le_rfl
  rwa [h₁,← hd] at hc

theorem minimizing {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∀ᶠ q in 𝓝 p, q ≠ p →
      let v := d.e.symm (extChartAt I p q)
      GoodRay g d.e v ∧ 0 < h v ∧ MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target ∧
        dist p q = Real.sqrt (g (extChartAt I p p) v v) ∧
        ∀ t ∈ Icc (0:ℝ) 1, dist ((extChartAt I p).symm (radial d.e v t)) q ≤ (1-t)*dist p q := by
  have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
  have hl := d.inv_limit.comp ht.tendsto
  have htar : ∀ᶠ y in 𝓝 (extChartAt I p p), y ∈ range I → y ∈ (extChartAt I p).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hg : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [d.distance_eq he,extChartAt_source_mem_nhds (I:=I) p,ht.eventually d.inverse_eq,
    hl.eventually (d.in_neighborhood htar),hl.eventually (d.stay hb hx),hl.eventually hg]
    with q hd hp hi hu hs hv
  intro hq
  let v := d.e.symm (extChartAt I p q)
  have hn : v ≠ 0 := by
    intro hz
    apply hq
    apply (extChartAt I p).injOn hp (mem_extChartAt_source p)
    exact hi.symm.trans ((congrArg d.e hz).trans d.germ.origin)
  have heq : d.e v = extChartAt I p q := hi
  have hp' : d.e v ∈ range I := by rw [heq]; exact mem_range_self _
  rw [hr] at hp'
  obtain ⟨ha,hw⟩ := hs hn hp'
  have hm : MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target := by
    intro t ht'
    apply hu t ht'
    rw [hr]
    exact ha t ht'
  exact ⟨hv,hw,hm,hd v rfl hv hm⟩

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## BundleOrder -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从光滑切丛度量取得首选图中任意阶的相对正则性。 -/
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
    {k : WithTop ℕ∞}
    [hmetric : IsContMDiffRiemannianBundle I k E (fun x : M => TangentSpace I x)]

theorem metricIn_order (p : M) :
    ContDiffWithinAt ℝ k (metricIn I p) (range I) (extChartAt I p p) := by
  obtain ⟨g,hg,h⟩ := hmetric.exists_contMDiff
  have hs := hg p
  rw [contMDiffAt_section] at hs
  have ht : ContMDiffAt I 𝓘(ℝ,Form E) k (metricAtPoint I p) p := by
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
end
end

/-! ## InteriorDisk -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 内点的正规坐标。使用同一张局部图，在中心附近逐点给出真实距离。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}


def openChart (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (p : M) : OpenPartialHomeomorph M E where
  toFun := extChartAt I p
  invFun := (extChartAt I p).symm
  source := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' interior (extChartAt I p).target
  target := interior (extChartAt I p).target
  map_source' := fun _ h => h.2
  map_target' := by
    intro y hy
    have ht := interior_subset hy
    exact ⟨(extChartAt I p).map_target ht,show extChartAt I p ((extChartAt I p).symm y) ∈ _ from
      ((extChartAt I p).right_inv ht).symm ▸ hy⟩
  left_inv' := fun _ h => (extChartAt I p).left_inv h.1
  right_inv' := fun _ h => (extChartAt I p).right_inv (interior_subset h)
  open_source := (continuousOn_extChartAt p).isOpen_inter_preimage
    (by rw [extChartAt_source]; exact (chartAt H p).open_source) isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm p).mono interior_subset

omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem openChart_mem (hp : p ∈ I.interior M) : p ∈ (openChart I p).source := by
  have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
  refine ⟨mem_extChartAt_source p,mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← nhdsWithin_eq_nhds.mpr hn]
  exact extChartAt_target_mem_nhdsWithin p

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem center_disk (hp : p ∈ I.interior M) :
    ∃ d : NormalDisk (metricIn I p) (extChartAt I p p),
      ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q);
        dist p q = Real.sqrt (metricIn I p (extChartAt I p p) v v) := by
  have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
  have hg := (metricIn_order (k:=3) I p).contDiffAt hn
  haveI : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  obtain ⟨d⟩ := normal_disk (interiorMetric I hp) hg
  have hl := d.inv_limit.comp (continuousAt_extChartAt (I:=I) p).tendsto
  have hm : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (openChart_mem hp).2
  have hr : ∀ᶠ v in 𝓝 (0:E), GoodRay (metricIn I p) d.e v := d.germ.rays d.metric d.smooth
  refine ⟨d,?_⟩
  filter_upwards [d.distance_eq (fun _ _ => rfl),hl.eventually hr,
    hl.eventually (d.in_neighborhood (eventually_mem_set.mpr hm))] with q he hv ht
  exact (he _ rfl hv (fun t h => ht t h)).1

end BoundaryArea.LC
end
end

/-! ## InteriorRadial -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 一条单位速距离线在内点附近由同一个速度向量描述，时间可取正负。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}

theorem interior_radial (h : UnitSegment γ L) (ht : t ∈ Ioo 0 L) (hi : γ t ∈ I.interior M) :
    let p := γ t
    ∃ (d : NormalDisk (metricIn I p) (extChartAt I p p)) (w : E),
      metricIn I p (extChartAt I p p) w w = 1 ∧
        ∀ᶠ s in 𝓝 t, extChartAt I p (γ s) = d.e ((s-t) • w) := by
  let p := γ t
  obtain ⟨d,hd⟩ := center_disk hi
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR,hseg⟩ := d.log_segment (fun _ _ => rfl) hg hd
  let r := min R (min t (L-t))
  have hr : 0 < r := lt_min hR (lt_min ht.1 (sub_pos.mpr ht.2))
  have h₀ : r ∈ Ioc 0 R := ⟨hr,min_le_left _ _⟩
  have h₁ : r ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₂ : t+r ≤ L := by
    have : r ≤ L-t := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨v,hv,ha⟩ := hseg r h₀ (fun s => γ (t+s)) (by simp) (h.forwards ht.1.le h₂)
  obtain ⟨w,hw,hb⟩ := hseg r h₀ (fun s => γ (t-s)) (by simp) (h.backwards ht.2.le h₁)
  have hopp : w = -v := by
    apply d.opposite (fun _ _ => rfl) hv hw
    filter_upwards [Ioc_mem_nhdsGT hr] with a ha'
    have h₃ := Ioc_subset_Icc_self ha'
    have h₄ : t+a ∈ Icc 0 L := ⟨by linarith [ht.1,h₃.1],by linarith [h₃.2]⟩
    have h₅ : t-a ∈ Icc 0 L := ⟨by linarith [h₃.2],by linarith [ht.2,h₃.1]⟩
    obtain ⟨hu,hew,_⟩ := ha a h₃
    obtain ⟨hz,hez,_⟩ := hb a h₃
    rw [radial,radial,← hew,← hez]
    refine ⟨mem_range_self _,mem_range_self _,?_⟩
    rw [PartialEquiv.left_inv _ hu,PartialEquiv.left_inv _ hz,h _ h₄ _ h₅,
      abs_of_nonneg (by linarith [h₃.1])]
    ring
  refine ⟨d,v,hv,?_⟩
  filter_upwards [Icc_mem_nhds (show t-r < t by linarith) (show t < t+r by linarith)]
    with s hs
  rcases le_total t s with hts | hst
  · have he := (ha (s-t) ⟨sub_nonneg.mpr hts,by linarith [hs.2]⟩).2.1
    rwa [show t+(s-t) = s by ring] at he
  · have he := (hb (t-s) ⟨sub_nonneg.mpr hst,by linarith [hs.1]⟩).2.1
    rwa [sub_sub_cancel,hopp,smul_neg,← neg_smul,neg_sub] at he

end BoundaryArea.LC
end
end

/-! ## AgreeRight -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 两条从同一点出发的最短线在同一正时刻相遇，则此后在公共定义域内相合。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem agree_right {η : ℝ → M} (h : UnitSegment γ L) (k : UnitSegment η L)
    (ht : t ∈ Ioo 0 L) (hi : γ t ∈ I.interior M)
    (h₀ : γ 0 = η 0) (he : γ t = η t) :
    γ =ᶠ[𝓝[>] t] η := by
  let p := γ t
  let φ := extChartAt I p
  obtain ⟨d,hd⟩ := center_disk hi
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR,hseg⟩ := d.log_segment (fun _ _ => rfl) hg hd
  let r := min R (min t (L-t))
  have hr : 0 < r := lt_min hR (lt_min ht.1 (sub_pos.mpr ht.2))
  have hR' : r ∈ Ioc 0 R := ⟨hr,min_le_left _ _⟩
  have h₁ : r ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₂ : t+r ≤ L := by
    have : r ≤ L-t := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨w,hw,hb⟩ := hseg r hR' (fun s => γ (t-s)) (by simp) (h.backwards ht.2.le h₁)
  have extend (ξ : ℝ → M) (k' : UnitSegment ξ L) (hz : γ 0 = ξ 0) (hp : γ t = ξ t) :
      ∀ a ∈ Icc 0 r, ξ (t+a) = φ.symm (d.e (a • (-w))) := by
    obtain ⟨v,hv,ha⟩ := hseg r hR' (fun s => ξ (t+s)) (by simpa using hp.symm)
      (k'.forwards ht.1.le h₂)
    have hopp : v = -w := by
      apply d.opposite (fun _ _ => rfl) hw hv
      filter_upwards [Ioc_mem_nhdsGT hr] with a ha'
      have h₃ := Ioc_subset_Icc_self ha'
      have h₄ : t+a ∈ Icc 0 L := ⟨by linarith [ht.1,h₃.1],by linarith [h₃.2]⟩
      have h₅ : t-a ∈ Icc 0 L := ⟨by linarith [h₃.2],by linarith [ht.2,h₃.1]⟩
      obtain ⟨hu,hew,_⟩ := ha a h₃
      obtain ⟨hz',hez,_⟩ := hb a h₃
      rw [radial,radial,← hew,← hez]
      refine ⟨mem_range_self _,mem_range_self _,?_⟩
      rw [PartialEquiv.left_inv _ hz',PartialEquiv.left_inv _ hu]
      have ht' := Ioo_subset_Icc_self ht
      have ho : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,ht.1.le.trans ht.2.le⟩
      apply le_antisymm
      · have H := dist_triangle (γ (t-a)) (γ t) (ξ (t+a))
        rw [h _ h₅ _ ht',hp,k' _ ht' _ h₄,
          abs_of_nonpos (by linarith [h₃.1] : t-a-t ≤ 0),
          abs_of_nonpos (by linarith [h₃.1] : t-(t+a) ≤ 0)] at H
        linarith
      · have H := dist_triangle (γ 0) (γ (t-a)) (ξ (t+a))
        rw [h _ ho _ h₅,hz,k' _ ho _ h₄,zero_sub,zero_sub,abs_neg,abs_neg,
          abs_of_nonneg h₄.1,abs_of_nonneg h₅.1] at H
        linarith
    intro a ha'
    obtain ⟨hsrc,heq,_⟩ := ha a ha'
    rw [← hopp,← heq,φ.left_inv hsrc]
  filter_upwards [Ioc_mem_nhdsGT (show t < t+r by linarith)] with s hs
  have hx : s-t ∈ Icc 0 r := ⟨sub_nonneg.mpr hs.1.le,by linarith [hs.2]⟩
  have hh := (extend γ h rfl rfl _ hx).trans (extend η k h₀ he _ hx).symm
  rwa [show t+(s-t) = s by ring] at hh

end BoundaryArea.LC
end
end

/-! ## SegmentUnique -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从点上的延续唯一性到整条最短线的不分叉。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem segment_unique {η : ℝ → M} (h : UnitSegment γ L) (k : UnitSegment η L)
    (hi : MapsTo γ (Ioo 0 L) (I.interior M)) (he : γ =ᶠ[𝓝[≥] (0:ℝ)] η) :
    EqOn γ η (Icc 0 L) := by
  let S := {t | γ t = η t}
  have hc : IsClosed (S ∩ Icc 0 L) := by
    have hs : S = (fun t => dist (γ t) (η t)) ⁻¹' {(0:ℝ)} := by
      ext t; simp only [S,mem_setOf_eq,mem_preimage,mem_singleton_iff,dist_eq_zero]
    rw [inter_comm,hs]
    exact (continuous_dist.comp_continuousOn (h.cont.prodMk k.cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h₀ := he.eq_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 by simp)
  suffices hh : Icc 0 L ⊆ S from fun _ ht => hh ht
  apply hc.Icc_subset_of_forall_mem_nhdsWithin h₀
  rintro s ⟨hs,h₁,h₂⟩
  rcases h₁.eq_or_lt with he'|he'
  · subst s
    exact he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact agree_right h k ⟨he',h₂⟩ (hi ⟨he',h₂⟩) h₀ hs

end BoundaryArea.LC
end
end

/-! ## SingleTrace -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 同一个初向量只能决定一条全局最短射线。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Manifold Bundle Set Filter Metric Topology
namespace BoundaryArea.Intrinsic.Flow
variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M} {f : Flow E p} {r : ℝ} {z : E} {γ η : ℝ → M}

theorem Continues.cont (h : f.Continues r z γ) : ContinuousOn γ (Icc 0 1) := by
  intro s hs
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have hu : Tendsto (fun t : ℝ => |t-s| * ‖z‖) (𝓝 s) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y:=s))).abs.mul
      (continuous_const (y:=‖z‖))).tendsto s)
  apply (hu.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.isom t ht s hs).symm

theorem Continues.unit (h : f.Continues r z γ) (hz : 0 < ‖z‖) :
    UnitSegment (fun t => γ (t/‖z‖)) ‖z‖ := by
  have ht (t) (hh : t ∈ Icc 0 ‖z‖) : t/‖z‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hh.1 hz.le,(div_le_one hz).mpr hh.2⟩
  intro s hs t hh
  rw [h.isom _ (ht s hs) _ (ht t hh),← sub_div,abs_div,abs_of_pos hz,div_mul_cancel₀ _ hz.ne']

def Single (f : Flow E p) (r : ℝ) : Prop :=
  ∀ ⦃z : E⦄ ⦃γ η : ℝ → M⦄, f.Continues r z γ → f.Continues r z η → EqOn γ η (Icc 0 1)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 V (fun x : M => TangentSpace I x)]

theorem single_of_short (f : Flow E p) (hr : 0 < r) (hs : ShortCharts (I.interior M)) :
    f.Single r := by
  intro z γ η h k
  rcases (norm_nonneg z).eq_or_lt with he|hz
  · intro s ha
    have hb : s * ‖z‖ < r := by rwa [← he,mul_zero]
    exact (h.germ _ ha hb).2.trans (k.germ _ ha hb).2.symm
  have hi : MapsTo (fun s => γ (s/‖z‖)) (Ioo 0 ‖z‖) (I.interior M) :=
    fun _ ha => hs.before hz h.cont h.isom ⟨div_pos ha.1 hz,(div_lt_one hz).mpr ha.2⟩
  have heq : (fun s => γ (s/‖z‖)) =ᶠ[𝓝[≥] (0:ℝ)] fun s => η (s/‖z‖) := by
    filter_upwards [Ico_mem_nhdsGE (lt_min hz hr)] with s ha
    have hb : s/‖z‖ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha.1 hz.le,(div_le_one hz).mpr (ha.2.le.trans (min_le_left _ _))⟩
    have ht : s / ‖z‖ * ‖z‖ < r := by
      rw [div_mul_cancel₀ _ hz.ne']
      exact ha.2.trans_le (min_le_right _ _)
    exact (h.germ _ hb ht).2.trans (k.germ _ hb ht).2.symm
  have H' := LC.segment_unique (h.unit hz) (k.unit hz) hi heq
  intro t ht
  have hh := H' (show t * ‖z‖ ∈ Icc 0 ‖z‖ from
    ⟨mul_nonneg ht.1 hz.le,mul_le_of_le_one_left hz.le ht.2⟩)
  simpa only [mul_div_cancel_right₀ _ hz.ne'] using hh

end BoundaryArea.Intrinsic.Flow
end
end

/-! ## GlobalFlow -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 紧致的逐点曲线空间给出全局最短向量域的闭性和端点的连续性。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Metric Topology
namespace BoundaryArea.Intrinsic.Flow
variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M} (f : Flow E p) {r : ℝ} {z : E} {γ η : ℝ → M}

def vectors (r : ℝ) := Prod.fst '' f.trajectories r

theorem mem_vectors : z ∈ f.vectors r ↔ ∃ γ, f.Continues r z γ := by
  constructor
  · rintro ⟨⟨x,a⟩,ha,hx⟩
    change x = z at hx
    subst x
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨(z,a),ha,rfl⟩

open Classical in
def endAt (r : ℝ) (z : E) : M :=
  if h : ∃ γ, f.Continues r z γ then h.choose 1 else p

variable {f}
theorem Continues.endpoint (h : f.Continues r z γ) (hs : f.Single r) :
    f.endAt r z = γ 1 := by
  have he : ∃ a, f.Continues r z a := ⟨γ,h⟩
  rw [endAt,dif_pos he]
  exact hs he.choose_spec h (right_mem_Icc.mpr zero_le_one)

theorem Continues.along (h : f.Continues r z γ) (hs : f.Single r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f.endAt r (t • z) = γ t := by
  simpa only [one_mul] using (h.truncate ht).endpoint hs

variable [CompactSpace M]

theorem closed_vectors (f : Flow E p) (r : ℝ) : IsClosed (f.vectors r) :=
  isClosedMap_fst_of_compactSpace _ (f.closed_trajectories r)

theorem Single.continuous (hs : f.Single r) : ContinuousOn (f.endAt r) (f.vectors r) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro A hA
  let Q := (f.trajectories r) ∩ (fun b : E × (ℝ → M) => b.2 1) ⁻¹' A
  have hQ : IsClosed Q := (f.closed_trajectories r).inter
    (hA.preimage ((continuous_apply (1:ℝ)).comp continuous_snd))
  have he : (f.vectors r).restrict (f.endAt r) ⁻¹' A =
      (Subtype.val : f.vectors r → E) ⁻¹' (Prod.fst '' Q) := by
    ext z
    change f.endAt r z ∈ A ↔ (z:E) ∈ Prod.fst '' Q
    obtain ⟨γ,hγ⟩ := f.mem_vectors.mp z.property
    constructor
    · intro h
      rw [hγ.endpoint hs] at h
      exact ⟨(z,γ),⟨hγ,h⟩,rfl⟩
    · rintro ⟨⟨x,a⟩,⟨ha,hh⟩,hx⟩
      change x = z.val at hx
      subst x
      change f.Continues r z.val a at ha
      rw [ha.endpoint hs]
      exact hh
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hQ).preimage continuous_subtype_val

def Single.globalFlow (hs : f.Single r) (h₀ : (0:E) ∈ f.T) : Flow E p where
  F := f.endAt r
  T := f.vectors r
  closed := f.closed_vectors r
  cont := hs.continuous
  origin := by
    have h : f.Continues r 0 (fun _ => p) := by
      refine ⟨rfl,fun s _ t _ => by simp,?_⟩
      intro t _ _
      rw [smul_zero,f.origin]
      exact ⟨h₀,rfl⟩
    exact h.endpoint hs
  star := by
    intro x hx t ht
    obtain ⟨a,ha⟩ := f.mem_vectors.mp hx
    exact f.mem_vectors.mpr ⟨_,ha.truncate ht⟩
  speed := by
    intro x hx s ha t hb
    obtain ⟨a,h⟩ := f.mem_vectors.mp hx
    rw [h.along hs ha,h.along hs hb,h.isom s ha t hb]

theorem Single.all_shortest (hs : f.Single r) (h₀ : (0:E) ∈ f.T) :
    (hs.globalFlow h₀).D = f.vectors r := by
  refine Set.Subset.antisymm inter_subset_left ?_
  intro x hx
  obtain ⟨a,h⟩ := f.mem_vectors.mp hx
  refine ⟨hx,?_⟩
  change dist (f.endAt r x) p = ‖x‖
  have hu := h.isom 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  rwa [h.start,← h.endpoint hs,sub_zero,abs_one,one_mul] at hu

end BoundaryArea.Intrinsic.Flow
end
end
