import BoundaryArea.DepthReverse

/-! 从深度微分不等式推出短弦抛物线估计与统一的弦长余弦比上界。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Four
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


structure Profile (F : ℝ → ℝ) (L b B k δ : ℝ) : Prop where
  length : 0 < L
  angle : 0 < b
  unit : b ≤ 1
  lower : 0 < B
  curvature : 0 < k
  width : 0 < δ
  start : F 0 = 0
  slope : derivWithin F (Icc 0 L) 0 = b
  local_bound : ∀ t ∈ Icc 0 L, t < δ → DepthAt F L B k t

theorem slope_step {D : ℝ → ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt F (D s) (Icc 0 t) s) :
    ∃ s ∈ Ioo 0 t, F t = F 0 + D s * t := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F D ht
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  rw [sub_zero,(eq_div_iff ht.ne')] at he
  exact ⟨s,hs,by linarith⟩

namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)

include H
theorem data (ht : t ≤ L) (hδ : t < δ) (s : ℝ) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt F (V₀ s) (Icc 0 t) s ∧ HasDerivWithinAt (V₀) (A₀ s) (Icc 0 t) s ∧
    -B ≤ A₀ s ∧ A₀ s ≤ -k * (1-(V₀ s)^2) ∧ A₀ s ≤ 0 := by
  have hu := H.local_bound s ⟨hs.1,hs.2.trans ht⟩ (hs.2.trans_lt hδ)
  exact ⟨hu.smooth.hasDerivWithinAt.mono (Icc_subset_Icc_right ht),
    hu.twice.hasDerivWithinAt.mono (Icc_subset_Icc_right ht),hu.lower,hu.upper,
    hu.upper.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.curvature.le)
      (sub_nonneg.mpr hu.speed))⟩

theorem rate (ht : t ∈ Icc 0 L) (hδ : t < δ) :
    b-B*t ≤ V₀ t ∧ V₀ t ≤ b := by
  rcases ht.1.eq_or_lt with e|h
  · rw [← e,H.slope,mul_zero,sub_zero]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).2.1)
  obtain ⟨_,_,hl,_,hu⟩ := H.data ht.2 hδ s (Ioo_subset_Icc_self hs)
  rw [he,H.slope]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl h.le]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hu h.le]

theorem value (ht : t ∈ Icc 0 L) (hδ : t < δ) :
    (b-B*t)*t ≤ F t ∧ F t ≤ b*t := by
  rcases ht.1.eq_or_lt with e|h
  · simp [← e,H.start]
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).1)
  obtain ⟨hl,hu⟩ := H.rate ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
  rw [he,H.start,zero_add]
  exact ⟨mul_le_mul_of_nonneg_right ((sub_le_sub_left
    (mul_le_mul_of_nonneg_left hs.2.le H.lower.le) _).trans hl) h.le,
    mul_le_mul_of_nonneg_right hu h.le⟩
end Profile

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Four
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)
include H

theorem rate_drop (ht : t ∈ Icc 0 L) (hδ : t < δ)
    (ha : ∀ s ∈ Ioo 0 t, A₀ s ≤ -a) : V₀ t ≤ b-a*t := by
  rcases ht.1.eq_or_lt with e|h
  · rw [← e,H.slope,mul_zero,sub_zero]
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).2.1)
  rw [he,H.slope]
  linarith [mul_le_mul_of_nonneg_right (ha s hs) h.le]

theorem parabola (ht : t ∈ Icc 0 L) (hδ : t < δ)
    (ha : ∀ s ∈ Ioo 0 t, A₀ s ≤ -a) : F t ≤ b*t-a*t^2/2 := by
  rcases ht.1.eq_or_lt with e|h
  · simp [← e,H.start]
  let W := fun s => F s - (b*s-a*s^2/2)
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt W (V₀ s - (b-a*s)) (Icc 0 t) s := by
    have hp : HasDerivAt (fun s => b*s-a*s^2/2) (b-a*s) s := by
      have he := ((hasDerivAt_id' s).const_mul b).sub
        ((((hasDerivAt_id' s).pow 2).const_mul a).div_const 2)
      convert he using 1
      norm_num
      ring
    exact (H.data ht.2 hδ s hs).1.sub hp.hasDerivWithinAt
  obtain ⟨s,hs,he⟩ := slope_step (D:=fun s => V₀ s - (b-a*s)) h hd
  have hv := H.rate_drop (a:=a) ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
    (fun u hu => ha u ⟨hu.1,hu.2.trans hs.2⟩)
  have hz : W 0 = 0 := by simp [W,H.start]
  have h₁ : W t ≤ 0 := by
    rw [he,hz,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) h.le
  exact sub_nonpos.mp h₁

theorem acute (ht : t ∈ Icc 0 L) (hδ : t < δ) (hb : B*t ≤ b/2) :
    b/2 ≤ V₀ t ∧ V₀ t ≤ b - k*(1-b^2)*t := by
  refine ⟨by linarith [(H.rate ht hδ).1],H.rate_drop ht hδ ?_⟩
  intro s hs
  have h₁ := (H.data ht.2 hδ s (Ioo_subset_Icc_self hs)).2.2.2.1
  have h₂ := H.rate ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
  have hh : 0 ≤ V₀ s := by
    linarith [H.angle,mul_le_mul_of_nonneg_left hs.2.le H.lower.le]
  rw [neg_mul] at h₁
  exact h₁.trans (neg_le_neg (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ hh h₂.2 2) _) H.curvature.le))

end Profile

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Four
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


theorem length_control {D : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ C > 0, ∀ {F : ℝ → ℝ} {L b}, Profile F L b B (1/2) δ → L ≤ D → L ≤ C*b := by
  let T := min (δ/2) (1/(2*B))
  have hT : 0 < T := by unfold T;positivity
  have h₀ : T < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h₁ : B*T ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      (show T ≤ 1/(2*B) from min_le_right _ _)
    linarith
  let C := max (2*D) (max 8 (8*D/T))
  have hc : 2*D ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,?_⟩
  intro F L b H hL
  have hb := H.angle
  rcases le_total (1/2) b with he|he
  · exact hL.trans ((show D ≤ 2*D*b by nlinarith).trans (mul_le_mul_of_nonneg_right hc hb.le))
  let t := min L T
  have ht : 0 < t := lt_min H.length hT
  have hu : t ∈ Icc 0 L := ⟨ht.le,min_le_left _ _⟩
  have hv : t ≤ T := min_le_right _ _
  have hd := hv.trans_lt h₀
  have hh := (H.local_bound t hu hd).nonneg.trans (H.parabola (a:=1/4) hu hd (by
    intro s hs
    have hq := H.rate ⟨hs.1.le,hs.2.le.trans hu.2⟩ (hs.2.trans hd)
    have hn : -(1/2) ≤ derivWithin F (Icc 0 L) s := by
      linarith [mul_le_mul_of_nonneg_left (hs.2.le.trans hv) hB.le]
    have hp := (H.data hu.2 hd _ (Ioo_subset_Icc_self hs)).2.2.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hq.2.trans he)) (sub_nonneg.mpr hn)]))
  have ha : t ≤ 8*b := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  rcases le_total L T with h|h
  · rw [show t = L from min_eq_left h] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hb.le)
  · rw [show t = T from min_eq_right h] at ha
    have hm : D ≤ 8*D/T*b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hT]
      linarith [mul_le_mul_of_nonneg_left ha hD.le]
    exact hL.trans (hm.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hb.le))

end BoundaryArea.Collar
end
