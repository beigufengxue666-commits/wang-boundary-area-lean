import BoundaryArea.ChordFrame

/-! 真实平行标架中径向曲率矩阵在闭弦上的一阶正则性，包括边界两端。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ : ℝ → M} {t : ℝ} {S : Set ℝ} {X Y : ∀ u, TangentSpace I (γ u)}

theorem within_one_of_rate {f v : ℝ → E} (ht : t ∈ S)
    (h : ∀ᶠ s in 𝓝[S] t, HasDerivWithinAt f (v s) S s ∧ ContinuousWithinAt v S s) :
    ContDiffWithinAt ℝ 1 f S t := by
  let U := {s | HasDerivWithinAt f (v s) S s ∧ ContinuousWithinAt v S s}
  have hu : U ∈ 𝓝[S] t := h
  let W := fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (v s)
  have hc : ContinuousOn W (S ∩ U) := by
    intro s hs
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.continuousAt.comp_continuousWithinAt
      hs.2.2).mono inter_subset_left
  have h₀ : S ∩ U ∈ 𝓝[insert t S] t := by
    rw [insert_eq_of_mem ht]
    exact inter_mem self_mem_nhdsWithin hu
  apply (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n:=0) (by simp)).mpr
  exact ⟨S ∩ U,h₀,by simp,W,fun _ hs => hs.2.1.mono inter_subset_left,
    (contDiffOn_zero.mpr hc) _ ⟨ht,mem_of_mem_nhdsWithin ht hu⟩⟩

theorem parallel_smooth [FiniteDimensional ℝ E] (ht : t ∈ S)
    (hγ : ContinuousWithinAt γ S t) (hs : UniqueDiffOn ℝ S)
    (hm : CurveModel I γ S t) (hx : ∀ s ∈ S, ParallelAt I γ S X s) :
    ContDiffWithinAt ℝ 1 (alongChart I γ (γ t) X) S t := by
  obtain ⟨g,c,he,hg,hc,hf⟩ := hm
  let φ := extChartAt I (γ t)
  let W := alongChart I γ (γ t) X
  let v := fun r => -gamma g (c r) (deriv c r) (W r)
  apply within_one_of_rate (v:=v) ht
  filter_upwards [self_mem_nhdsWithin,hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds
    (I:=I) (γ t)),mem_nhdsWithin_of_mem_nhds (hc.eventually (by norm_num)),
    mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hf)),
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually hg.eventually)] with r hr hp h₀ h₁ h₂
  have ha : (φ ∘ γ) =ᶠ[𝓝[S] r] c := eventually_nhdsWithin_iff.mpr h₁
  have hb : extChartAt I (γ t) (γ r) = c r := ha.eq_of_nhdsWithin hr
  have h₃ := hx r hr _ (show γ r ∈ φ.source from hp)
  have hd := ((h₀.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    ha hb).derivWithin (hs r hr)
  have h₄ := gamma_extension (x:=extChartAt I (γ t) (γ r)) he I.uniqueDiffOn (mem_range_self _)
    (by rw [hb]; exact h₂)
  rw [h₄,hb,hd] at h₃
  have h₅ : ContinuousAt (deriv c) r :=
    (h₀.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  exact ⟨h₃,(((h₂.regular.continuousAt.comp h₀.continuousAt).clm_apply h₅).continuousWithinAt.clm_apply
    h₃.continuousWithinAt).neg⟩
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ : ℝ → M} {t : ℝ} {S : Set ℝ} {X Y : ∀ u, TangentSpace I (γ u)}

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)] {p q : M}

theorem radial_pair_chart (hp : γ t ∈ (extChartAt I p).source)
    (V X Y : ∀ s, TangentSpace I (γ s)) :
    inner ℝ (operator I (γ t) (V t) (X t)) (Y t) =
      metricIn I p (extChartAt I p (γ t))
        (curvatureOn (metricIn I p) (range I) (extChartAt I p (γ t))
          (alongChart I γ p X t) (alongChart I γ p V t) (alongChart I γ p V t))
        (alongChart I γ p Y t) := by
  have h (W : ∀ s, TangentSpace I (γ s)) :
      liftAt I p (γ t) (alongChart I γ p W t) = W t :=
    (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hp) _
  have he := riemann_in_chart hp (alongChart I γ p X t) (alongChart I γ p V t)
    (alongChart I γ p V t)
  rw [h,h,← operator_riemann] at he
  generalize curvatureOn (metricIn I p) (range I) (extChartAt I p (γ t))
    (alongChart I γ p X t) (alongChart I γ p V t) (alongChart I γ p V t) = u at he ⊢
  rw [he,metricIn,(extChartAt I p).left_inv hp,metricAtPoint_apply,h]

omit [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)] in
theorem radial_pair_c1
    {g : E → Form E} (he : EqOn g (metricIn I (γ t)) (range I))
    (hg : MetricAt g (extChartAt I (γ t) (γ t)))
    (hd : ContDiffAt ℝ 3 g (extChartAt I (γ t) (γ t)))
    (hc : ContDiffWithinAt ℝ 1 (extChartAt I (γ t) ∘ γ) S t)
    {U B C : ℝ → E} (hu : ContDiffWithinAt ℝ 1 U S t)
    (hb : ContDiffWithinAt ℝ 1 B S t) (hk : ContDiffWithinAt ℝ 1 C S t) :
    ContDiffWithinAt ℝ 1 (fun r =>
      let x := extChartAt I (γ t) (γ r)
      metricIn I (γ t) x (curvatureOn (metricIn I (γ t)) (range I) x (B r) (U r) (U r)) (C r)) S t := by
  let c := extChartAt I (γ t) ∘ γ
  have hΓ : ContDiffAt ℝ 2 (gamma g) (c t) := gamma_order hg.pos (by norm_num; exact hd)
  have h₁ := (hΓ.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp_contDiffWithinAt t hc
  have h₂ := (hΓ.fderiv_right (m:=1) (by norm_num)).comp_contDiffWithinAt t hc
  have h₃ := (hd.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)).comp_contDiffWithinAt t hc
  have hR := (((h₂.clm_apply hb).clm_apply hu).clm_apply hu).add
    ((h₁.clm_apply hb).clm_apply ((h₁.clm_apply hu).clm_apply hu))
  have hT := (((h₂.clm_apply hu).clm_apply hb).clm_apply hu).add
    ((h₁.clm_apply hu).clm_apply ((h₁.clm_apply hb).clm_apply hu))
  have hf : ContDiffWithinAt ℝ 1 (fun r => g (c r)
    (curvatureForm (gamma g (c r)) (fderiv ℝ (gamma g) (c r)) (B r) (U r) (U r)) (C r)) S t :=
    (h₃.clm_apply (hR.sub hT)).clm_apply hk
  have hp : ∀ᶠ r in 𝓝[S] t, MetricAt g (c r) := hc.continuousWithinAt.eventually hg.eventually
  have hh r (hr : MetricAt g (c r)) : metricIn I (γ t) (c r)
      (curvatureOn (metricIn I (γ t)) (range I) (c r) (B r) (U r) (U r)) (C r) =
      g (c r) (curvatureForm (gamma g (c r)) (fderiv ℝ (gamma g) (c r)) (B r) (U r) (U r)) (C r) := by
    have hm : c r ∈ range I := mem_range_self _
    rw [curvature_extension he I.uniqueDiffOn hm hr,he hm]
  exact hf.congr_of_eventuallyEq (hp.mono hh) (hh t hg)
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance KpathTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

omit [IsRiemannianManifold I4 M] in
theorem metric_germ_four (p : M) : ∃ G, EqOn G (metricIn I4 p) (range I4) ∧
    MetricAt G (extChartAt I4 p p) ∧ ContDiffAt ℝ 3 G (extChartAt I4 p p) := by
  by_cases hp : p ∈ (I4).interior M
  · exact ⟨_,fun _ _ => rfl,interiorMetric I4 hp,
      (metricIn_order (k:=3) I4 p).contDiffAt (mem_interior_iff_mem_nhds.mp hp)⟩
  have hq : p ∈ (I4).boundary M := by rwa [← ModelWithCorners.compl_interior]
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) (⟨p,hq⟩ : (I4).boundary M)
  exact ⟨g,he,hm,by simpa using hg⟩

namespace ChordFrame
variable (b : ChordFrame γ L)

theorem K_smooth (hc : (height4.boundaryForm M).lower 1) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun s => b.K s i j) (Icc 0 L) := by
  intro t ht
  have hp : γ t ∈ (extChartAt I4 (γ t)).source := mem_extChartAt_source _
  obtain ⟨g,he,hg,hd⟩ := metric_germ_four (γ t)
  have hm := segment_model hc b.length b.unit b.inside ht
  have hW (k : Fin 4) := parallel_smooth ht (b.unit.cont t ht)
    (uniqueDiffOn_Icc b.length) hm (b.parallel k)
  obtain ⟨_,c,_,_,h₀,h₁⟩ := hm
  have h₂ : ContDiffWithinAt ℝ 1 (extChartAt I4 (γ t) ∘ γ) (Icc 0 L) t :=
    ((h₀.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt).congr_of_eventuallyEq
      h₁ (h₁.eq_of_nhdsWithin ht)
  apply (radial_pair_c1 he hg hd h₂ (hW 0) (hW j.succ) (hW i.succ)).congr_of_eventuallyEq
  · filter_upwards [(b.unit.cont t ht).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I:=I4) (γ t))] with s hs
    exact radial_pair_chart (show γ s ∈ (extChartAt I4 (γ t)).source from hs)
      (b.vec 0) (b.vec j.succ) (b.vec i.succ)
  · exact radial_pair_chart hp (b.vec 0) (b.vec j.succ) (b.vec i.succ)
end ChordFrame
end BoundaryArea.Four
end
