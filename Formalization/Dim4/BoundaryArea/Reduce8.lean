import BoundaryArea.Poly8
import BoundaryArea.Weight8

/-! # 清分母的等价关系。每次使用乘法消去不等式的因子都严格为正。 -/
noncomputable section
namespace BoundaryArea.Eight
variable {t z : ℝ}

def remainder (t z : ℝ) :=
  z*w z - F8 t z (ψ t) (ψ' t) 0 - (31/2)*t^5*(t-z)^2/z^2*R8 t z -
    12/28*(t-z)^2 - pay t z

set_option maxHeartbeats 1000000 in
theorem ys_id (ht : 0 < t) (hz : 0 < z) :
    Ys t z = z^2*Y8 t z := by
  unfold Ys Y8 D
  norm_num
  field_simp
  ring

theorem ys_pos (ht : 0 < t) (hz : 0 < z) : 0 < Ys t z := by
  have h : Ys t z = 2*(t^2-11*t*z/4)^2 + 12*z^2*(t^2-121/192)^2 +
      (7-14641/3072)*z^2 + 4*t^3*z^3 := by unfold Ys; ring
  rw [h]
  have hh : (0:ℝ) < 7-14641/3072 := by norm_num
  positivity

set_option maxHeartbeats 1500000 in
theorem r_id (ht : 0 < t) (hz : 0 < z) :
    Ys t z * R8 t z = t^2*(7*z-2*t+2*t*z^2)^2 := by
  have hy := ys_pos ht hz
  rw [ys_id ht hz] at hy ⊢
  have hp : 0 < Y8 t z := pos_of_mul_pos_right hy (sq_nonneg z)
  unfold R8 ξ8
  field_simp
  ring

set_option maxHeartbeats 3000000 in
theorem fs_id (ht : 0 < t) (hz : 0 < z) :
    Fs t z = 2*z^2 * F8 t z (short t) (ds t) 0 := by
  unfold F8 X8 short ds D Fs
  norm_num
  field_simp
  ring

set_option maxHeartbeats 3000000 in
theorem fl_id (ht : 0 < t) (hz : 0 < z) :
    t^11*Fl (1/t) z = 2*z^2 * F8 t z (long t) (dl t) 0 := by
  unfold F8 X8 long dl D Fl
  norm_num
  field_simp
  ring

set_option maxHeartbeats 2500000 in
theorem ps_id (ht : 0 < t) (hz : 0 < z) (ht1 : t ≤ 1) :
    Ps t z = 56*z^2*Ys t z * remainder t z := by
  unfold Ps remainder pay ψ ψ'
  rw [fs_id ht hz, if_pos ht1, if_pos ht1, if_pos ht1]
  have hR := r_id ht hz
  unfold W w
  field_simp
  linarith only [congrArg (fun q : ℝ => 868*t^5*(t-z)^2*q) hR]

set_option maxHeartbeats 3000000 in
theorem pl_id (ht : 0 < t) (hz : 0 < z) (ht1 : 1 < t) :
    t^15 * Pl (1/t) z = 56*z^2*Ys t z * remainder t z := by
  have hy : t^4*Yl (1/t) z = Ys t z := by unfold Ys Yl; field_simp
  have hf := fl_id ht hz
  have hR := r_id ht hz
  unfold Pl remainder pay ψ ψ'
  simp only [if_neg ht1.not_ge]
  unfold W w
  have h₁ : t^11 * (z^2*(56*(1/t)^11*(5+2*z^2-10*z^4-10*z^6+21*z^8-8*(1-z))
      - 24*(1/t)^9*(1-1/t*z)^2) - 28*Fl (1/t) z) =
      z^2*(56*(5+2*z^2-10*z^4-10*z^6+21*z^8-8*(1-z))-24*(t-z)^2)
      - 56*z^2*F8 t z (long t) (dl t) 0 := by
    rw [mul_sub, ← mul_assoc (t^11) 28, mul_right_comm (t^11) 28, hf]
    field_simp
    ring
  have h₂ : t^15 * (868*(1/t)^4*(7*(1/t)*z-2+2*z^2)^2*(1-1/t*z)^2) =
      868*t^5*(t-z)^2*(Ys t z * R8 t z) := by
    rw [hR]
    field_simp
  rw [mul_sub, h₂]
  rw [show (15:ℕ) = 11+4 by decide, pow_add, mul_mul_mul_comm, h₁, hy]
  field_simp
  ring

end BoundaryArea.Eight
