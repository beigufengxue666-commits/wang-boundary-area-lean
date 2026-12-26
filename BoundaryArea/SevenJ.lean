import BoundaryArea

/-! # 七维，z = 1 处的一元下界 -/
noncomputable section
namespace BoundaryArea.Odd
def cubic (v t : ℝ) :=
  v + (4*v-2)*(1-t) + (19*v-5)/2*(1-t)^2 + (529*v-179)/30*(1-t)^3

def J (v t : ℝ) :=
  (1-3*v)*(1+2*t) + (172-527*v)/5*t^2 +
  (2157*v-707)/10*t^3 + (174-529*v)/5*t^4

variable {t v G : ℝ}

set_option maxHeartbeats 900000 in
lemma j_bound (lo : 327400/1000000 ≤ v) (hi : v ≤ 327405/1000000)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    85/100000 + 31/1000*(t-8/11)^2 ≤ J v t := by
  let A := (24481*v-7996)/605
  let B := (6799*v-2209)/110
  let C := (174-529*v)/5
  let r := (584949-1786399*v)/73205
  let s := (101631-310221*v)/73205
  have hA : 31/1000 ≤ A := by unfold A; linarith only [lo]
  have hB : 0 ≤ B := by unfold B; linarith only [lo]
  have hC : 0 ≤ C := by unfold C; linarith only [hi]
  have hr : 85/100000 ≤ r := by unfold r; linarith only [hi]
  have hs : 85/100000 ≤ s := by unfold s; linarith only [hi]
  have hid : J v t = (t-8/11)^2*(A+B*t+C*t^2) + (1-t)*r + t*s := by
    unfold J A B C r s
    ring
  rw [hid]
  have h : 31/1000 ≤ A+B*t+C*t^2 :=
    le_trans (le_trans hA (le_add_of_nonneg_right (mul_nonneg hB ht)))
      (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (t-8/11)),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left hs ht]

set_option maxHeartbeats 900000 in
theorem cubic_bound (lo : 327400/1000000 ≤ v) (hi : v ≤ 327405/1000000)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hG : 0 ≤ G - cubic v t) (hG' : G - cubic v t ≤ (1-t)^4/90) :
    7/10000*(1-t)^2 ≤ 1-3*v-t^6+3*t^2*(2*t-1)*G := by
  have hid : 1-3*v-t^6+3*t^2*(2*t-1)*G =
      J v t * (1-t)^2 + 3*t^2*(2*t-1)*(G-cubic v t) := by
    unfold J cubic
    ring
  rw [hid]
  have hJ := j_bound lo hi ht ht1
  have hsq := sq_nonneg (1-t)
  rcases le_total (1/2) t with h | h
  · have h₁ : 7/10000 ≤ J v t := by linarith only [hJ, sq_nonneg (t-8/11)]
    have h₂ : 0 ≤ 2*t-1 := by linarith
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h₁ hsq) (by positivity)
  · have h₁ : 7/10000+1/810 ≤ J v t := by
      have h₂ : (5/22)^2 ≤ (t-8/11)^2 := by
        nlinarith only [h, sq_nonneg (t-1/2)]
      linarith only [hJ, h₂]
    have h₂ : t^2*(1-2*t) ≤ 1/27 := by
      linarith only [mul_nonneg (sq_nonneg (1-3*t)) (show 0 ≤ 1+6*t by positivity)]
    have h₃ : (1-t)^4 ≤ (1-t)^2 := by
      have hh : (1-t)^2 ≤ 1 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hh hsq]
    have h₄ : 0 ≤ t^2*(1-2*t) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right h₁ hsq,
      mul_le_mul_of_nonneg_left hG' h₄, mul_le_mul_of_nonneg_right h₂ (pow_nonneg
        (sub_nonneg.mpr ht1) 4), h₃]

end BoundaryArea.Odd
