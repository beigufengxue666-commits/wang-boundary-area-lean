import Eight.Problem
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! ## NormalChange -/
/-! 半空间坐标变换携带指定方向的单位法向，定向用正切锥判定。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16384
open Set Filter Topology Manifold
open scoped ContDiff
namespace BoundaryArea.LC.Fermi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g G : E → Form E} {h : E →L[ℝ] ℝ} {x y : E}

omit [FiniteDimensional ℝ E] in
theorem match_normals (hp : Positive (g x)) (hq : Positive (G y))
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hi : ∀ u v, g x u v = G y (T u) (T v))
    (v w : E) (hv : g x v v = 1) (hw : G y w w = 1)
    (ha : ∀ u, 0 ≤ g x v u → 0 ≤ G y w (T u)) : T v = w := by
  let c := G y w (T v)
  have hc : 0 ≤ c := ha v (by rw [hv]; exact zero_le_one)
  have ht₀ (u : E) (hu : g x v u = 0) : G y w (T u) = 0 := by
    have hn := ha (-u) (by rw [map_neg,hu,neg_zero])
    rw [map_neg,map_neg,neg_nonneg] at hn
    exact le_antisymm hn (ha u hu.ge)
  have ht₁ (u : E) : G y w (T u) = g x v u * c := by
    have he := ht₀ (u - (g x v u) • v) (by rw [map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self])
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul] at he
    exact sub_eq_zero.mp he
  obtain ⟨b,hb⟩ := ht w
  have he := ht₁ b
  rw [hb,hw,hp.symm v b,hi,hb] at he
  change 1 = c * c at he
  have hc' : c = 1 := by nlinarith
  have hn : G y (T v - w) (T v - w) = 0 := by
    rw [map_sub (G y),ContinuousLinearMap.sub_apply,map_sub,map_sub,← hi,hv,
      hq.symm (T v) w,hw,show G y w (T v) = 1 from hc']
    norm_num
  apply sub_eq_zero.mp
  by_contra h
  exact (hq.pos _ h).ne' hn

theorem inward_change (hp : Positive (g x)) (hq : Positive (G y)) (hh : h ≠ 0)
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hi : ∀ u v, g x u v = G y (T u) (T v))
    (ha : ∀ u, 0 ≤ h u → 0 ≤ h (T u)) :
    T (inward g h x) = inward G h y := by
  apply match_normals hp hq T ht hi _ _ (unit hp hh) (unit hq hh)
  intro u hu
  rw [inward_pair hp] at hu
  rw [inward_pair hq]
  exact mul_nonneg (inv_pos.mpr (span_pos hq hh)).le
    (ha u (nonneg_of_mul_nonneg_right hu (inv_pos.mpr (span_pos hp hh))))

omit [FiniteDimensional ℝ E] in
theorem side_preserved {F : E → E} {T : E →L[ℝ] E} {S : Set E}
    (hs : S = {z | 0 ≤ h z}) (hx : h x = 0) (hy : h (F x) = 0)
    (hm : MapsTo F S S) (hd : HasFDerivWithinAt F T S x) (u : E) (hu : 0 ≤ h u) :
    0 ≤ h (T u) := by
  have he : IsLocalMinOn (h ∘ F) S x := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change h (F x) ≤ h (F z)
    rw [hy]
    have hv := hm hz
    rwa [hs] at hv
  apply he.hasFDerivWithinAt_nonneg (h.hasFDerivAt.comp_hasFDerivWithinAt x hd)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hs,mem_setOf_eq,map_add,hx,zero_add,map_smul,smul_eq_mul]
  exact mul_nonneg (le_of_lt ht) hu

end BoundaryArea.LC.Fermi
end

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance changeTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem inward_chart {p q : M} {x : (I8).boundary M}
    (hp : (x:M) ∈ (extChartAt I8 p).source) (hq : (x:M) ∈ (extChartAt I8 q).source)
    (h₁ : Positive (metricIn I8 p (extChartAt I8 p (x:M))))
    (h₂ : Positive (metricIn I8 q (extChartAt I8 q (x:M)))) :
    tangentCoordChange I8 p q (x:M)
      (inward (metricIn I8 p) height8.h (extChartAt I8 p (x:M))) =
      inward (metricIn I8 q) height8.h (extChartAt I8 q (x:M)) := by
  refine inward_change h₁ h₂ height8.nonzero _ ?_ (metric_change hp hq) ?_
  · intro v
    refine ⟨tangentCoordChange I8 q p (x:M) v,?_⟩
    exact (tangentCoordChange_comp (I:=I8) (w:=q) (x:=p) (y:=q) (z:=(x:M)) (v:=v)
      ⟨⟨hq,hp⟩,hq⟩).trans (tangentCoordChange_self (I:=I8) (v:=v) hq)
  let F := extChartAt I8 q ∘ (extChartAt I8 p).symm
  have hF : height8.h (F (extChartAt I8 p (x:M))) = 0 := by
    unfold F
    rw [Function.comp_apply,(extChartAt I8 p).left_inv hp]
    exact (wall_chart hq).mp x.property
  exact side_preserved height8.model ((wall_chart hp).mp x.property) hF
    (fun _ _ => mem_range_self _) ((change_smooth hp hq).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt

end Problem

end BoundaryArea.Eight
end

/-! ## LiftJet -/
/-! 法向迹的一阶数据及其拼接。边界处函数值取零，因而截断时无额外法向项。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance liftTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi
variable [IsManifold I8 ∞ M]


def TraceAt (u : M → ℝ) (x : (I8).boundary M) (w : ℝ) : Prop :=
  u (x:M) = 0 ∧ ∀ p : M, (x:M) ∈ (extChartAt I8 p).source →
    ∃ A : Space 8 →L[ℝ] ℝ, HasFDerivWithinAt (rep u p) A (range I8) (extChartAt I8 p (x:M)) ∧
      A (inward (metricIn I8 p) height8.h (extChartAt I8 p (x:M))) = -w

variable {u v : M → ℝ} {x : (I8).boundary M} {w r : ℝ}

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] in
theorem TraceAt.add (hu : TraceAt u x w) (hv : TraceAt v x r) :
    TraceAt (fun y => u y + v y) x (w+r) := by
  refine ⟨by simp only [hu.1,hv.1,add_zero],fun p hp => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.2 p hp
  obtain ⟨B,hB,hb⟩ := hv.2 p hp
  exact ⟨A+B,hA.add hB,by rw [ContinuousLinearMap.add_apply,ha,hb,neg_add]⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] in
theorem TraceAt.congr (hu : TraceAt u x w) (h : v =ᶠ[𝓝 (x:M)] u) :
    TraceAt v x w := by
  refine ⟨h.eq_of_nhds.trans hu.1,fun p hp => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.2 p hp
  have ht : Tendsto (extChartAt I8 p).symm (𝓝[range I8] (extChartAt I8 p (x:M))) (𝓝 (x:M)) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  have he : rep v p =ᶠ[𝓝[range I8] (extChartAt I8 p (x:M))] rep u p := h.comp_tendsto ht
  exact ⟨A,hA.congr_of_eventuallyEq he (he.eq_of_nhdsWithin (mem_range_self _)),ha⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem rep_regular (hv : ContMDiff I8 𝓘(ℝ,ℝ) 3 v) {p y : M}
    (hp : y ∈ (extChartAt I8 p).source) :
    ContDiffWithinAt ℝ 3 (rep v p) (range I8) (extChartAt I8 p y) := by
  have hc := contMDiffWithinAt_extChartAt_symm_range (n:=3) p ((extChartAt I8 p).map_source hp)
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp ((hv _).comp_contMDiffWithinAt _ hc)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] in
theorem TraceAt.mul (hu : TraceAt u x w) (hv : ContMDiff I8 𝓘(ℝ,ℝ) 3 v) :
    TraceAt (fun y => v y * u y) x (v (x:M) * w) := by
  refine ⟨by simp only [hu.1,mul_zero],fun p hp => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.2 p hp
  have hB := ((rep_regular hv hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  refine ⟨_,hB.mul hA,?_⟩
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,rep,Function.comp_apply,(extChartAt I8 p).left_inv hp,
    hu.1,ha,zero_mul,add_zero,mul_neg]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] in
theorem trace_zero : TraceAt (fun _ : M => 0) x 0 :=
  ⟨rfl,fun _ _ => ⟨0,hasFDerivWithinAt_const _ _ _, by simp⟩⟩

end Problem

end BoundaryArea.Eight
end

/-! ## LiftLocal -/
/-! 构造法向导数为一的局部函数并截断。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance bumpTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi
variable [IsManifold I8 ∞ M]


def minusHeight (q z : M) := -height8.h (extChartAt I8 q z)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] in
theorem height_trace {x : (I8).boundary M} {q : M}
    (hq : (x:M) ∈ (extChartAt I8 q).source) :
    TraceAt (minusHeight q) x (spanNorm (metricIn I8 q) height8.h (extChartAt I8 q (x:M))) := by
  have hq' := (positive_on_chart hq).self_of_nhdsWithin (mem_range_self _)
  refine ⟨neg_eq_zero.mpr ((wall_chart hq).mp x.property),fun p hp => ?_⟩
  have hp' := (positive_on_chart hp).self_of_nhdsWithin (mem_range_self _)
  have hT := ((change_smooth hp hq).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  let T := tangentCoordChange I8 p q (x:M)
  refine ⟨-(height8.h.comp T),(height8.h.hasFDerivAt.comp_hasFDerivWithinAt _ hT).neg,?_⟩
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply]
  unfold T
  rw [inward_chart hp hq hp' hq',inward_height hq' height8.nonzero]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem scale_smooth {g : Space 8 → Form (Space 8)} {z : Space 8}
    (hp : Positive (g z)) (hg : ContDiffAt ℝ 3 g z) :
    ContDiffAt ℝ 3 (fun y => (spanNorm g height8.h y)⁻¹) z := by
  obtain ⟨e,he⟩ := hp.equiv
  have ha : ContDiffAt ℝ 3 ContinuousLinearMap.inverse (g z) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hu : ContDiffAt ℝ 3 (up g height8.h) z :=
    (ha.comp z hg).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ 3 (spanNorm g height8.h) z :=
    (height8.h.contDiff.contDiffAt.comp z hu).sqrt (up_pos hp height8.nonzero).ne'
  exact hs.inv (span_pos hp height8.nonzero).ne'

theorem patch_trace (q : (I8).boundary M) :
    ∃ a b : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 3 a ∧ ContMDiff I8 𝓘(ℝ,ℝ) 3 b ∧
      (∀ x : (I8).boundary M, TraceAt a x (b (x:M))) ∧ (b =ᶠ[𝓝 (q:M)] fun _ => 1) := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) q
  let φ := extChartAt I8 (q:M)
  let d := fun z => (spanNorm g height8.h z)⁻¹
  have hd : ContDiffAt ℝ 3 d (φ (q:M)) := scale_smooth hm.pos (by simpa using hg)
  have hq : ∀ᶠ y in 𝓝 (q:M), ContDiffAt ℝ 3 d (φ y) :=
    (continuousAt_extChartAt (I:=I8) (q:M)).eventually (hd.eventually (by simp))
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I8) (q:M)).mem_iff.mp hq
  let v := fun y => b y * d (φ y)
  have hb₁ : ContMDiff I8 𝓘(ℝ,ℝ) 3 b := b.contMDiff.of_le ENat.LEInfty.out
  have hv : ContMDiff I8 𝓘(ℝ,ℝ) 3 v := by
    intro y
    by_cases hy : y ∈ tsupport b
    · have h₀ : ContDiffAt ℝ 3 d (φ y) := hb hy
      exact (hb₁ y).mul ((contMDiffAt_iff_contDiffAt.mpr h₀).comp y
        (contMDiffAt_extChartAt' (I:=I8) (b.tsupport_subset_chartAt_source hy)))
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    exact show b z * d (φ z) = 0 by rw [show b z = 0 from hz,zero_mul]
  let a := fun y => v y * minusHeight (q:M) y
  have hz {y : M} (hy : y ∉ tsupport b) : a =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z h
    unfold a v
    rw [show b z = 0 from h,zero_mul,zero_mul]
  refine ⟨a,b,?_,hb₁,?_,b.eventuallyEq_one⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · exact (hv y).mul (((contMDiffAt_iff_contDiffAt.mpr height8.h.contDiff.contDiffAt).comp y
        (contMDiffAt_extChartAt' (I:=I8) (b.tsupport_subset_chartAt_source hy))).neg)
    exact contMDiffAt_const.congr_of_eventuallyEq (hz hy)
  intro x
  by_cases hx : (x:M) ∈ tsupport b
  · have hs := b.tsupport_subset_extChartAt_source hx
    have ht := (height_trace hs).mul hv
    have hp := (positive_on_chart hs).self_of_nhdsWithin (mem_range_self _)
    have hd' : d (φ (x:M)) = (spanNorm (metricIn I8 (q:M)) height8.h (φ (x:M)))⁻¹ := by
      unfold d spanNorm up
      rw [he (show φ (x:M) ∈ range I8 from mem_range_self _)]
    unfold v at ht
    rw [hd',mul_assoc,inv_mul_cancel₀ (span_pos hp height8.nonzero).ne',mul_one] at ht
    exact ht
  rw [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]
  exact trace_zero.congr (hz hx)

end Problem

end BoundaryArea.Eight
end

/-! ## LiftGlobal -/
/-! 从局部高度函数构造全局光滑延拓。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance gluedWallTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi
variable [IsManifold I8 ∞ M]


theorem trace_one [CompactSpace M] :
    ∃ u : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 3 u ∧ ∀ x : (I8).boundary M, TraceAt u x 1 := by
  classical
  haveI : CompactSpace ((I8).boundary M) := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  choose a b ha hb htab h₁ using (patch_trace (M:=M))
  let W := fun q => {x : (I8).boundary M | (b q =ᶠ[𝓝 (x:M)] fun _ => 1)}
  have hw (q) : W q ∈ 𝓝 q :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (eventually_eventually_nhds.mpr (h₁ q))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun q => interior (W q))
    (fun _ => isOpen_interior) (fun q _ => mem_iUnion.mpr ⟨q,mem_interior_iff_mem_nhds.mpr (hw q)⟩)
  have aux (I : Finset ((I8).boundary M)) :
      ∃ u : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 3 u ∧ ∀ x ∈ ⋃ q ∈ I, W q, TraceAt u x 1 := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,contMDiff_const,by simp⟩
    | @insert q I _ ih =>
      obtain ⟨v,hv,ht⟩ := ih
      let u := fun y => a q y + (1-b q y) * v y
      refine ⟨u,(ha q).add ((contMDiff_const.sub (hb q)).mul hv),?_⟩
      rw [Finset.set_biUnion_insert]
      intro x hx
      rcases hx with hx|hx
      · have he : b q =ᶠ[𝓝 (x:M)] (fun _ => 1) := hx
        have ht' := htab q x
        rw [he.eq_of_nhds] at ht'
        apply ht'.congr
        filter_upwards [he] with y hy
        unfold u
        rw [hy,sub_self,zero_mul,add_zero]
      · have ht' := (htab q x).add ((ht x hx).mul (contMDiff_const (c:=(1:ℝ)) |>.sub (hb q)))
        rw [mul_one,add_sub_cancel] at ht'
        exact ht'
  obtain ⟨u,hu,ht⟩ := aux s
  refine ⟨u,hu,fun x => ht x ?_⟩
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion₂.mpr ⟨q,hq,interior_subset hx⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem extend_potential {u : M → ℝ} (hu : ContMDiff I8 𝓘(ℝ,ℝ) 3 u) :
    ∃ v : Potential M, v.val = u := by
  obtain ⟨a,w,ha,hw⟩ := Wall.weights 3
  let b := EuclideanSpace.single (0:Fin 8) (1:ℝ)
  have hb : height8.h b = 1 := by
    change EuclideanSpace.single (0:Fin 8) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  let ext := fun x : (I8).boundary M => Wall.prolong height8.h b a w (rep u (x:M))
  refine ⟨⟨u,?_,ext,?_,?_⟩,rfl⟩
  · intro y hy
    have hp := mem_extChartAt_source (I:=I8) y
    exact (rep_regular hu hp).contDiffAt (mem_interior_iff_mem_nhds.mp (interior_chart hp hy))
  · intro x
    have hd : ContDiffWithinAt ℝ (↑(3:ℕ)) (rep u (x:M)) (range I8)
        (extChartAt I8 (x:M) (x:M)) := by
      norm_num
      exact rep_regular hu (mem_extChartAt_source _)
    have he : range I8 = Wall.pos height8.h := height8.model
    have h₀ := (I8).uniqueDiffOn
    rw [he] at hd h₀
    have h := Wall.prolong_smooth h₀ (fun i => (ha i).le) hb (height8.zero_height x) hw hd
    simpa using h
  intro x
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [height8.model] at hz
  exact Wall.inside b a w _ hz

end Problem

end BoundaryArea.Eight
end

/-! ## Lift -/
/-! 对任意光滑数据构造具有所需法向导数的势函数。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance liftFinalTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi
variable [IsManifold I8 ∞ M]


open Neumann
variable (hc : (height8.boundaryForm M).lower 1)

omit [IsManifold I8 ∞ M] in
theorem trace_prescribed {u : Potential M} {f : M → ℝ} {c : ℝ}
    (ht : ∀ x : (I8).boundary M, TraceAt u.val x (f (x:M)-c)) : Prescribed hc u f c := by
  intro x
  let φ := extChartAt I8 (x:M)
  let z := φ (x:M)
  let g := wallG hc x
  let S := {v | height8.h v = 0}
  have hs : S ⊆ range I8 := by
    rw [height8.model]
    exact fun v hv => (show height8.h v = 0 from hv).ge
  have he : ∀ᶠ y in 𝓝[range I8] z,
      (u.ext x) =ᶠ[𝓝[range I8] y] rep u.val (x:M) :=
    eventually_eventually_nhdsWithin.mpr (u.agrees x)
  have h₁ := (u.smooth x).eventually (by simp)
  have h₂ := (wallG_metric hc x).eventually
  have h₃ := nhdsWithin_mono z hs
  have hv : ∀ᶠ y in 𝓝[range I8] z, y ∈ φ.target := extChartAt_target_mem_nhdsWithin (I:=I8) (x:M)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono h₃,Eventually.filter_mono h₃ hv,
    h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds] with y hy hy' hp hd hg
  have hr := hs hy
  have hw : φ.symm y ∈ (I8).boundary M := by
    apply (wall_chart (φ.map_target hp)).mpr
    change φ (φ.symm y) 0 = 0
    rw [φ.right_inv hp]
    exact hy
  obtain ⟨A,hA,ha⟩ := (ht ⟨φ.symm y,hw⟩).2 (x:M) (φ.map_target hp)
  change HasFDerivWithinAt _ _ _ (φ (φ.symm y)) at hA
  change A (inward (metricIn I8 (x:M)) height8.h (φ (φ.symm y))) = -(f (φ.symm y)-c) at ha
  rw [φ.right_inv hp] at hA ha
  have hD := (hd.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s:=range I8)
  have hf := (I8).uniqueDiffOn y hr
  have heq := hf.eq hD (hA.congr_of_eventuallyEq hy' (hy'.eq_of_nhdsWithin hr))
  change g y (outer g height8.h y) (grad g (u.ext x) y) = f (φ.symm y) - c
  have hpos : Positive (g y) := hg.pos
  rw [hpos.symm,grad_eq hpos,heq,outer,map_neg]
  have hi : inward g height8.h y = inward (metricIn I8 (x:M)) height8.h y := by
    unfold inward spanNorm up g
    rw [wallG_agrees hc x hr]
  rw [hi,ha,neg_neg]

theorem lift [CompactSpace M] (f : M → ℝ) (hf : ContMDiff I8 𝓘(ℝ,ℝ) ∞ f) (c : ℝ) :
    ∃ u : Potential M, Prescribed hc u f c ∧ ContMDiff I8 𝓘(ℝ,ℝ) 3 u.val ∧
      ∀ x : (I8).boundary M, u.val (x:M) = 0 := by
  obtain ⟨r,hr,ht⟩ := trace_one (M:=M)
  have h₀ : ContMDiff I8 𝓘(ℝ,ℝ) 3 (fun y => f y - c) :=
    (hf.of_le ENat.LEInfty.out).sub contMDiff_const
  obtain ⟨u,hu⟩ := extend_potential (h₀.mul hr)
  have h₁ (x : (I8).boundary M) : TraceAt u.val x (f (x:M) - c) := by
    rw [hu]
    simpa only [mul_one] using (ht x).mul h₀
  exact ⟨u,trace_prescribed hc h₁,by rw [hu]; exact h₀.mul hr,fun x => (h₁ x).1⟩

end Problem

end BoundaryArea.Eight
end
