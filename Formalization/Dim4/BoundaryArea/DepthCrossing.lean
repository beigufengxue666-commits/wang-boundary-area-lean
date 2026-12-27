import BoundaryArea.DepthProfile

/-! 选择统一截断常数，证明正横截角的交点存在、唯一以及有限步长的估计。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Four
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


structure Crossing (F : ℝ → ℝ) (L b k δ K r t : ℝ) : Prop where
  step : t ∈ Ioo 0 L
  small : t < δ
  target : F t = r
  pos : 0 < derivWithin F (Icc 0 L) t
  near : b*t ≤ 2*r
  depth : r ≤ b*t
  quadratic : b*t ≤ r + K*t^2
  angle : derivWithin F (Icc 0 L) t ≤ b - k*(1-b^2)*t

def Large (B C K : ℝ) : Prop :=
  0 < K ∧ B ≤ K ∧ C ≤ K ∧ 2*C ≤ K ∧ 4*B*C ^ 2 ≤ K

theorem large_exists (B C : ℝ) : ∃ K, Large B C K := by
  exact ⟨max 1 (max B (max C (max (2*C) (4*B*C ^ 2)))),by unfold Large;grind⟩

variable {C : ℝ}

theorem step_size (hL : 0 < L) (hb : 0 < b) (hδ : 0 < δ) (hC : 0 < C)
    (hc : L ≤ C*b) (hK : Large B C K) (hr : 0 < r) (hr' : r < δ^2/(2*C))
    (ht : K*r < L^2) :
    0 < 2*r/b ∧ 2*r/b < L ∧ 2*r/b < δ ∧ B*(2*r/b) ≤ b/2 := by
  have h₁ : 2*C*r < L*(C*b) :=
    (mul_le_mul_of_nonneg_right hK.2.2.2.1 hr.le).trans_lt
      (ht.trans_le (by rw [sq];exact mul_le_mul_of_nonneg_left hc hL.le))
  have h₂ : 2*r/b < L := by
    rw [div_lt_iff₀ hb]
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith
  refine ⟨by positivity,h₂,?_,?_⟩
  · rcases lt_or_ge L δ with h|h
    · exact h₂.trans h
    · rw [div_lt_iff₀ hb]
      apply lt_of_mul_lt_mul_left _ hC.le
      rw [lt_div_iff₀ (by positivity)] at hr'
      linarith [mul_le_mul_of_nonneg_left (h.trans hc) hδ.le]
  · have h₃ : 4*B*C ^ 2*r < (C*b)^2 :=
      (mul_le_mul_of_nonneg_right hK.2.2.2.2 hr.le).trans_lt
        (ht.trans_le (pow_le_pow_left₀ hL.le hc 2))
    rw [← mul_div_assoc,div_le_iff₀ hb]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hC)
    linarith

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

theorem crossing {C : ℝ} (hC : 0 < C) (hc : L ≤ C*b) (hK : Large B C K)
    (hr : 0 < r) (hr' : r < δ^2/(2*C)) (ht : K*r < L^2) :
    ∃ t, Crossing F L b k δ K r t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := step_size H.length H.angle H.width hC hc hK hr hr' ht
  let T := 2*r/b
  have h₅ : b*T = 2*r := by unfold T;field_simp [H.angle.ne']
  have h₆ : r ≤ F T := by
    have he := (H.value ⟨h₁.le,h₂.le⟩ h₃).1
    have hf := mul_le_mul_of_nonneg_right h₄ h₁.le
    unfold T at h₅ ⊢
    linarith
  have hf : ContinuousOn F (Icc 0 T) := fun t h =>
    (H.data h₂.le h₃ t h).1.continuousWithinAt
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc h₁.le hf
    (show r ∈ Icc (F 0) (F T) from ⟨H.start.symm ▸ hr.le,h₆⟩)
  have ht₀ : 0 < t := lt_of_le_of_ne ht'.1 (by
    intro e;rw [← e,H.start] at he;exact hr.ne he)
  have htL := ht'.2.trans_lt h₂
  have hd := ht'.2.trans_lt h₃
  have hm : B*t ≤ b/2 := (mul_le_mul_of_nonneg_left ht'.2 H.lower.le).trans h₄
  obtain ⟨hv,ha⟩ := H.acute ⟨ht₀.le,htL.le⟩ hd hm
  obtain ⟨hl,hu⟩ := H.value ⟨ht₀.le,htL.le⟩ hd
  refine ⟨t,⟨ht₀,htL⟩,hd,he,(half_pos H.angle).trans_le hv,
    (mul_le_mul_of_nonneg_left ht'.2 H.angle.le).trans_eq h₅,he.symm.trans_le hu,?_,ha⟩
  linarith [mul_le_mul_of_nonneg_right hK.2.1 (sq_nonneg t)]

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

theorem before {s : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < L) (hδ : t < δ)
    (hp : 0 < V₀ t) : F s < F t := by
  have hd (a : ℝ) (ha : a ∈ Icc s t) :
      HasDerivAt F (V₀ a) a ∧ HasDerivAt (V₀) (A₀ a) a ∧ A₀ a ≤ 0 := by
    have hn := Icc_mem_nhds (hs.trans_le ha.1) (ha.2.trans_lt ht)
    have h := H.local_bound a ⟨(hs.trans_le ha.1).le,(ha.2.trans_lt ht).le⟩ (ha.2.trans_lt hδ)
    exact ⟨h.smooth.hasDerivWithinAt.hasDerivAt hn,h.twice.hasDerivWithinAt.hasDerivAt hn,
      h.upper.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.curvature.le)
      (sub_nonneg.mpr h.speed))⟩
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope F (V₀) hst
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).1)
  have hm : Icc a t ⊆ Icc s t := Icc_subset_Icc_left ha.1.le
  obtain ⟨u,hu,hv⟩ := exists_hasDerivAt_eq_slope (V₀) (A₀) ha.2
    (fun x hx => (hd x (hm hx)).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hm (Ioo_subset_Icc_self hx))).2.1)
  have hn := (hd u (hm (Ioo_subset_Icc_self hu))).2.2
  rw [hv,div_le_iff₀ (sub_pos.mpr ha.2),zero_mul] at hn
  have hpos := hp.trans_le (sub_nonpos.mp hn)
  rw [he,lt_div_iff₀ (sub_pos.mpr hst),zero_mul] at hpos
  exact sub_pos.mp hpos

theorem single {s : ℝ} (hs : s ∈ Ioo 0 L) (ht : t ∈ Ioo 0 L) (hs' : s < δ) (ht' : t < δ)
    (hv : 0 < V₀ s) (hu : 0 < V₀ t) (he : F s = F t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact ((H.before hs.1 h ht.2 ht' hu).ne he).elim
  · exact h
  · exact ((H.before ht.1 h hs.2 hs' hv).ne he.symm).elim

end Profile

end BoundaryArea.Collar
end
