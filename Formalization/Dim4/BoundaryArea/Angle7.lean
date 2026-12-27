import BoundaryArea.Taylor

/-! # 七维的交换项。从角权导数的多项式上界推出全局及大角的比较。 -/
noncomputable section
open Set
namespace BoundaryArea.Odd

def envelope (s : ℝ) :=
  -5335/100000*(1-s^5) + 1318/10000*(s-s^5) - 766/10000*(s^2-s^5)

def prim (s : ℝ) :=
  -5335/100000*s + 1318/20000*s^2 - 766/30000*s^3 - 185/600000*s^6

theorem envelope_max (s : ℝ) (hs : 0 ≤ s) : envelope s ≤ 34/10000 := by
  unfold envelope
  linarith only [sq_nonneg (s-659/766), pow_nonneg hs 5]

theorem envelope_drop {w p : ℝ → ℝ} (h : First w p) (hp : ∀ t ∈ I, p t ≤ envelope (1-t)) :
    w (3/5) ≤ w 0 := by
  have hd : First (fun t => -prim (1-t)) (fun t => envelope (1-t)) := by
    intro s _
    have du := (hasDerivAt_id' s).const_sub 1
    have d₁ := (du.const_mul (-5335/100000)).fun_add ((du.fun_pow 2).const_mul (1318/20000))
    have d₂ := (d₁.fun_sub ((du.fun_pow 3).const_mul (766/30000))).fun_sub
      ((du.fun_pow 6).const_mul (185/600000))
    refine d₂.neg.congr_deriv ?_
    unfold envelope
    norm_num
    ring
  have he := h.compare hd hp (a := 0) (b := 3/5) ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num [prim] at he
  linarith only [he]

/-- 使用 W(0,x) 关于 x 单调不增和 w'(0)=0，省去对 w' 零点的讨论。 -/
theorem large_order {w p q : ℝ → ℝ} (h : Twice w p q) (hq : AntitoneOn q I)
    (hp : p 0 = 0) (hdrop : w (3/5) ≤ w 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (hl : 3/5 ≤ b) :
    w b ≤ w a := by
  have h0 : 0 ∈ I := ⟨le_rfl, zero_le_one⟩
  have H (x : ℝ) : w x = w 0 + W w p q 0 x * x^2 := by
    simpa only [hp, sub_zero, zero_mul, add_zero] using taylor w p q 0 x
  have hw := h.W_anti hq h0 ha h0 hb le_rfl hab
  have he : W w p q 0 (3/5) ≤ 0 := by linarith only [hdrop, H (3/5)]
  have hn := (h.W_anti hq h0 (z := 3/5) ⟨by norm_num, by norm_num⟩ h0 hb le_rfl hl).trans he
  have hs := pow_le_pow_left₀ ha.1 hab 2
  linarith only [H a, H b, mul_le_mul_of_nonneg_right hw (sq_nonneg a),
    mul_le_mul_of_nonpos_left hs hn]

theorem large_exchange {w p q : ℝ → ℝ} (h : Twice w p q) (hq : AntitoneOn q I)
    (hp : p 0 = 0) (he : ∀ t ∈ I, p t ≤ envelope (1-t))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hl : 3/5 < a ∨ 3/5 < b) :
    (a-b)*(w a-w b) ≤ 0 := by
  have hdrop := envelope_drop h.d he
  rcases le_total a b with hab | hab
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
      (sub_nonneg.mpr (large_order h hq hp hdrop ha hb hab (by rcases hl with hh|hh <;> linarith)))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
      (sub_nonpos.mpr (large_order h hq hp hdrop hb ha hab (by rcases hl with hh|hh <;> linarith)))

end BoundaryArea.Odd
