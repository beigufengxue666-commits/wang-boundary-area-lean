import BoundaryArea
import Mathlib.Data.Real.Sqrt

/-!
# 五维和七维的长弦
令 y²=t。直接比较 E(1,z) 与 E(t,z)，不用对长弦求二次导数。
展开只涉及 y-1 的一元式，符号用有理数线性算术逐项验证。
-/
noncomputable section
open Set Filter Topology
namespace BoundaryArea.Odd
def B (m : ℕ) (v : ℝ) := ((m+1)*v-2)/(5/2)
def A (m : ℕ) (v : ℝ) := v - B m v

def Tail (m : ℕ) (v : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 1 ≤ y → g (y^2) = A m v + B m v / y^5 ∧
    deriv g (y^2) = -(5/2)*B m v / y^7

def U (m : ℕ) (v y : ℝ) :=
  A m v * (y^(2*m)-1) + B m v * (y^(2*m-5)-1)
def V (m : ℕ) (v y : ℝ) :=
  A m v * (y^(2*m-2)-1) + B m v * (y^(2*m-7)-1)
def Y (m : ℕ) (v y : ℝ) := B m v * (y^(2*m-7)-1)
def P (m : ℕ) (v y : ℝ) :=
  1 - y^(2*m) + m*U m v y - m/2 * V m v y - (y^2-1)^2/25
def R (m : ℕ) (v y : ℝ) := 2*U m v y - m/2 * V m v y + 5/2*Y m v y

variable {m : ℕ} {v y z : ℝ} {g : ℝ → ℝ}

private theorem quad (ha : B m v ≤ A m v) (hb : 0 ≤ B m v) (hy : 1 ≤ y)
    (hz : z ≤ 1) : 0 ≤ U m v y - 5/4*z*Y m v y := by
  have h₁ : 0 ≤ A m v := hb.trans ha
  have h₂ := sub_nonneg.mpr (one_le_pow₀ hy (n := 2*m-7))
  have h₃ : 0 ≤ Y m v y := mul_nonneg hb h₂
  have h₄ : Y m v y ≤ A m v * (y^(2*m)-1) :=
    mul_le_mul ha (sub_le_sub (pow_le_pow_right₀ hy (Nat.sub_le _ _)) le_rfl) h₂ h₁
  have h₅ : Y m v y ≤ B m v * (y^(2*m-5)-1) := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (pow_le_pow_right₀ hy (show 2*m-7 ≤ 2*m-5 by omega)) le_rfl) hb
  unfold U
  linarith only [h₃, h₄, h₅, mul_le_mul_of_nonneg_right hz h₃]

set_option maxHeartbeats 1800000 in
private theorem identity (hd : m = 4 ∨ m = 6) (h : Tail m v g)
    (hy : 1 ≤ y) (hz : 0 < z) :
    E m g 1 z - E m g (y^2) z - (y^2-1)^2/25 =
    P m v y + (1/z-1)*R m v y + (1/z-1)^2*(U m v y - 5/4*z*Y m v y) := by
  have hy' : 0 < y := by linarith
  have h₁ := h 1 le_rfl
  rw [one_pow] at h₁
  obtain ⟨h₂,h₃⟩ := h y hy
  unfold E D
  rw [h₁.1, h₁.2, h₂, h₃]
  unfold P R U V Y
  rcases hd with rfl|rfl <;> norm_num <;> field_simp <;> ring

private theorem estimate (hd : m = 4 ∨ m = 6) (h : Tail m v g)
    (ha : B m v ≤ A m v) (hb : 0 ≤ B m v) (hy : 1 ≤ y)
    (hz : 0 < z) (hz1 : z ≤ 1) (hp : 0 ≤ P m v y) (hr : 0 ≤ R m v y) :
    E m g (y^2) z + 1/25*(y^2-1)^2 ≤ E m g 1 z := by
  have h₁ : 0 ≤ 1/z-1 := sub_nonneg.mpr ((le_div_iff₀ hz).mpr (by simpa using hz1))
  have hi := identity hd h hy hz
  linarith only [hi, hp, mul_nonneg h₁ hr,
    mul_nonneg (sq_nonneg (1/z-1)) (quad ha hb hy hz1)]

set_option maxHeartbeats 1500000 in
private theorem P4 (hi : v ≤ 43275/100000) (hy : 1 ≤ y) :
    0 ≤ P 4 v y := by
  let l := y-1
  have hl : 0 ≤ l := sub_nonneg.mpr hy
  have h : P 4 v y =
          l^8*(11/5 - 4*v) +
          l^7*(88/5 - 32*v) +
          l^6*(60 - 110*v) +
          l^5*(568/5 - 212*v) +
          l^4*(3249/25 - 250*v) +
          l^3*(2196/25 - 176*v) +
          l^2*(696/25 - 58*v) := by
    unfold P U V A B l
    norm_num
    ring
  rw [h]
  repeat' apply add_nonneg
  all_goals apply mul_nonneg <;> first | positivity | linarith only [hi]

set_option maxHeartbeats 1500000 in
private theorem R4 (lo : 43243/100000 ≤ v) (hi : v ≤ 43275/100000) (hy : 1 ≤ y) :
    0 ≤ R 4 v y := by
  let l := y-1
  have hl : 0 ≤ l := sub_nonneg.mpr hy
  have h : R 4 v y =
          l^8*(8/5 - 2*v) +
          l^7*(64/5 - 16*v) +
          l^6*(216/5 - 54*v) +
          l^5*(80 - 100*v) +
          l^4*(88 - 110*v) +
          l^3*(56 - 68*v) +
          l^2*(16 - 14*v) +
          l*(9*v - 2) := by
    unfold R U V Y A B l
    norm_num
    ring
  rw [h]
  repeat' apply add_nonneg
  all_goals apply mul_nonneg <;> first | positivity | linarith only [lo, hi]

theorem long5 {t : ℝ} (h : Tail 4 v g) (lo : 43243/100000 ≤ v) (hi : v ≤ 43275/100000)
    (ht : 1 ≤ t) (hz : 0 < z) (hz1 : z ≤ 1) :
    E 4 g t z + 1/25*(t-1)^2 ≤ E 4 g 1 z := by
  have hy : 1 ≤ Real.sqrt t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
  have ha : B 4 v ≤ A 4 v := by unfold A B; norm_num; linarith
  have hb : 0 ≤ B 4 v := by unfold B; norm_num; linarith
  have H := estimate (by decide) h ha hb hy hz hz1 (P4 hi hy) (R4 lo hi hy)
  rwa [Real.sq_sqrt (by linarith : 0 ≤ t)] at H

set_option maxHeartbeats 1500000 in
private theorem P6 (hi : v ≤ 327405/1000000) (hy : 1 ≤ y) :
    0 ≤ P 6 v y := by
  let l := y-1
  have hl : 0 ≤ l := sub_nonneg.mpr hy
  have h : P 6 v y =
          l^12*(19/5 - 54*v/5) +
          l^11*(228/5 - 648*v/5) +
          l^10*(1242/5 - 3537*v/5) +
          l^9*(812 - 2322*v) +
          l^8*(1773 - 5103*v) +
          l^7*(13584/5 - 39444*v/5) +
          l^6*(14868/5 - 43638*v/5) +
          l^5*(11532/5 - 34242*v/5) +
          l^4*(30524/25 - 3666*v) +
          l^3*(10096/25 - 1224*v) +
          l^2*(1646/25 - 201*v) := by
    unfold P U V A B l
    norm_num
    ring
  rw [h]
  repeat' apply add_nonneg
  all_goals apply mul_nonneg <;> first | positivity | linarith only [hi]

set_option maxHeartbeats 1500000 in
private theorem R6 (lo : 327400/1000000 ≤ v) (hi : v ≤ 327405/1000000) (hy : 1 ≤ y) :
    0 ≤ R 6 v y := by
  let l := y-1
  have hl : 0 ≤ l := sub_nonneg.mpr hy
  have h : R 6 v y =
          l^12*(8/5 - 18*v/5) +
          l^11*(96/5 - 216*v/5) +
          l^10*(516/5 - 1161*v/5) +
          l^9*(328 - 738*v) +
          l^8*(684 - 1539*v) +
          l^7*(4888/5 - 10988*v/5) +
          l^6*(4816/5 - 10766*v/5) +
          l^5*(3146/5 - 6871*v/5) +
          l^4*(234 - 459*v) +
          l^3*(38*v + 12) +
          l^2*(109*v - 32) +
          l*(43*v - 14) := by
    unfold R U V Y A B l
    norm_num
    ring
  rw [h]
  repeat' apply add_nonneg
  all_goals apply mul_nonneg <;> first | positivity | linarith only [lo, hi]

theorem long7 {t : ℝ} (h : Tail 6 v g) (lo : 327400/1000000 ≤ v) (hi : v ≤ 327405/1000000)
    (ht : 1 ≤ t) (hz : 0 < z) (hz1 : z ≤ 1) :
    E 6 g t z + 1/25*(t-1)^2 ≤ E 6 g 1 z := by
  have hy : 1 ≤ Real.sqrt t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
  have ha : B 6 v ≤ A 6 v := by unfold A B; norm_num; linarith
  have hb : 0 ≤ B 6 v := by unfold B; norm_num; linarith
  have H := estimate (by decide) h ha hb hy hz hz1 (P6 hi hy) (R6 lo hi hy)
  rwa [Real.sq_sqrt (by linarith : 0 ≤ t)] at H

end BoundaryArea.Odd
