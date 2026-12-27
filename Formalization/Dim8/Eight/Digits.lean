import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 整数系数的逐项比较。以 2^(r+1) 为基数，先控制全部系数的和，再逐位检验。
所有数值恒等式均由 Lean 内核核对。 -/
namespace BoundaryArea.Packed
open Finset
set_option maxHeartbeats 1600000
def encode (b n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * b^i

theorem enc_digit {b n : ℕ} {a : ℕ → ℕ} (hb : 0 < b)
    (ha : ∀ i < n, a i < b) {i : ℕ} (hi : i < n) :
    encode b n a / b^i % b = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have he : encode b (n+1) a = a 0 + b * encode b n (fun j => a (j+1)) := by
      unfold encode
      rw [sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt (ha 0 (by omega))]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (ha 0 (by omega)),zero_add]
      exact ih (fun j hj => ha _ (by omega)) (by omega)

theorem enc_top {r n i : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j < n, a j < 2^(r+1)) (hi : i < n) :
    (encode (2^(r+1)) n a).testBit (r+(r+1)*i) = true ↔ 2^r ≤ a i := by
  have he := enc_digit (by positivity : 0 < 2^(r+1)) ha hi
  rw [← pow_mul] at he
  rw [← Nat.testBit_div_two_pow]
  have h := Nat.testBit_mod_two_pow (encode (2^(r+1)) n a / 2^((r+1)*i)) (r+1) r
  rw [he] at h
  simp only [show r < r+1 by omega, decide_true, Bool.true_and] at h
  rw [← h,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have h₀ := ha i hi
  have h₁ : a i / 2^r < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa [pow_succ',Nat.mul_comm] using h₀)
  rw [Nat.mod_eq_of_lt h₁]
  have h₂ : 1 ≤ a i / 2^r ↔ 1 * 2^r ≤ a i := Nat.le_div_iff_mul_le (by positivity)
  rw [one_mul] at h₂
  omega

def mask (r n : ℕ) := ((2^(r+1))^n-1) / (2^(r+1)-1) * 2^r

theorem enc_mask (r n : ℕ) :
    encode (2^(r+1)) n (fun _ => 2^r) = mask r n := by
  have h : 1 < 2^(r+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hs (b : ℕ) (hb : 1 < b) (k : ℕ) :
      (∑ i ∈ range k, b^i)*(b-1)+1=b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_mul,add_right_comm,ih,Nat.mul_sub,mul_one,pow_succ]
      have hh := Nat.mul_le_mul_left (b^k) hb.le
      rw [mul_one] at hh
      omega
  unfold encode mask
  rw [← mul_sum, mul_comm, ← hs _ h n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem digit_le {r n : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ i < n, p i < 2^r) (hq : ∀ i < n, q i < 2^r)
    (h : (mask r n + encode (2^(r+1)) n q - encode (2^(r+1)) n p) &&& mask r n = mask r n)
    {i : ℕ} (hi : i < n) : p i ≤ q i := by
  let b := 2^(r+1)
  let d := fun j => 2^r + q j - p j
  have hd : ∀ j < n, d j < 2^(r+1) := by
    intro j hj
    unfold d
    rw [pow_succ]
    have := hq j hj
    omega
  have ht : ∀ _j < n, 2^r < 2^(r+1) := fun _ _ =>
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have he : mask r n + encode b n q - encode b n p = encode b n d := by
    rw [← enc_mask]
    apply Nat.sub_eq_of_eq_add
    change encode b n _ + encode b n q = encode b n d + encode b n p
    unfold encode
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← add_mul,← add_mul]
    congr 1
    have := hp j (mem_range.mp hj)
    change 2^r + q j = (2^r + q j - p j) + p j
    omega
  rw [he] at h
  have hm : (mask r n).testBit (r+(r+1)*i) = true := by
    rw [← enc_mask]
    exact (enc_top (a:=fun _ => 2^r) ht hi).mpr le_rfl
  have ht' := congrArg (fun x : ℕ => x.testBit (r+(r+1)*i)) h
  simp only [Nat.testBit_and,hm,Bool.and_true] at ht'
  have hf := (enc_top hd hi).mp ht'
  have := hp i hi
  unfold d at hf
  omega

end BoundaryArea.Packed
