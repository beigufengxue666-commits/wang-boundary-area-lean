import BoundaryArea
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # 八维的显式权函数及接合 -/
noncomputable section
open Set Filter Topology
namespace BoundaryArea.Eight

def w (z : ℝ) := 5+2*z^2-10*z^4-10*z^6+21*z^8
def short (t : ℝ) := 52+28/t^2+10/t^4+28*t^2-62*t^4
def long (t : ℝ) := 56-288*(t-1)+972*(t-1)^2
def ds (t : ℝ) := -56/t^3-40/t^5+56*t-248*t^3
def dl (t : ℝ) := -288+1944*(t-1)
def ψ (t : ℝ) := if t ≤ 1 then short t else long t
def ψ' (t : ℝ) := if t ≤ 1 then ds t else dl t
def g (c t : ℝ) := (ψ t-62*c*t^2+31*c^2*t^4)/(625/2)
def weight (z : ℝ) := w z / (625/2)
def pay (t z : ℝ) :=
  if t ≤ 1 then (w z-w t+7*(z-t))^2/14 else (1-z)*(8-w z)

variable {t z : ℝ}

theorem w_bounds (hz : 0 < z) (hz1 : z ≤ 1) : 0 < w z ∧ w z ≤ 8 := by
  have h : 0 ≤ 1-z^2 := by nlinarith
  constructor
  · have he : w z = 5*(1-z^2)^4 + 22*z^2*(1-z^2)^3 +
        24*z^4*(1-z^2)^2 + 6*z^8 + 2*z^4*(1-2*z^2)^2 := by unfold w; ring
    rw [he]
    positivity
  · have he : 8-w z = (1-z^2)*(3+z^2+11*z^4+21*z^6) := by unfold w; ring
    exact sub_nonneg.mp (by rw [he]; positivity)

theorem deriv_short (ht : 0 < t) : HasDerivAt short (ds t) t := by
  have h := hasDerivAt_id' t
  have h₂ := h.fun_pow 2
  have h₄ := h.fun_pow 4
  have hu := ((hasDerivAt_const t (28 : ℝ)).fun_div h₂ (pow_pos ht 2).ne').const_add 52
  have hv := (hasDerivAt_const t (10 : ℝ)).fun_div h₄ (pow_pos ht 4).ne'
  refine (((hu.fun_add hv).fun_add (h₂.const_mul 28)).fun_sub (h₄.const_mul 62)).congr_deriv ?_
  unfold ds
  norm_num
  field_simp
  ring

theorem deriv_long (t : ℝ) : HasDerivAt long (dl t) t := by
  have hd := (hasDerivAt_id' t).sub_const 1
  refine (((hd.const_mul 288).const_sub 56).fun_add
    ((hd.fun_pow 2).const_mul 972)).congr_deriv ?_
  unfold dl
  norm_num
  ring

theorem psi_deriv (ht : 0 < t) : HasDerivAt ψ (ψ' t) t := by
  rcases lt_trichotomy t 1 with h | h | h
  · rw [ψ', if_pos h.le]
    refine (deriv_short ht).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_pos hx.le
  · subst t
    have hs : HasDerivWithinAt ψ (ψ' 1) (Iic 1) 1 := by
      rw [ψ', if_pos le_rfl]
      apply (deriv_short zero_lt_one).hasDerivWithinAt.congr_of_mem _ (show (1 : ℝ) ∈ Iic 1 from mem_Iic.mpr le_rfl)
      exact fun x hx => if_pos hx
    have hl : HasDerivWithinAt ψ (ψ' 1) (Ici 1) 1 := by
      rw [show ψ' 1 = dl 1 by norm_num [ψ',ds,dl]]
      apply (deriv_long 1).hasDerivWithinAt.congr_of_mem _ (show (1 : ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl)
      intro x hx
      rcases (show 1 ≤ x from hx).eq_or_lt with h|h
      · subst x
        norm_num [ψ,short,long]
      · exact if_neg h.not_ge
    have hu := hs.union hl
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [ψ', if_neg h.not_ge]
    refine (deriv_long t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with x hx
    exact if_neg hx.not_ge

theorem psi_lower (ht : 0 < t) : 104/3 ≤ ψ t := by
  unfold ψ
  split
  · rename_i he
    have hh := pow_le_one₀ ht.le he (n := 2)
    have hq : t^4 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
    have h₂ : 28 ≤ 28/t^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h₄ : 10 ≤ 10/t^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    unfold short
    linarith only [h₂,h₄,hh,hq]
  · unfold long
    linarith only [sq_nonneg (t-1-4/27)]

theorem g_lower (ht : 0 < t) (c : ℝ) : 22/1875 ≤ g c t := weight8 (psi_lower ht) c t

theorem deriv_g (ht : 0 < t) (c : ℝ) :
    deriv (g c) t = (ψ' t-124*c*t+124*c^2*t^3)/(625/2) := by
  have h := hasDerivAt_id' t
  have hd := ((psi_deriv ht).fun_sub ((h.fun_pow 2).const_mul (62*c))).fun_add
    ((h.fun_pow 4).const_mul (31*c^2))
  have he : HasDerivAt (g c) _ t := hd.div_const (625/2)
  rw [he.deriv]
  norm_num
  ring

theorem scaled (ht : 0 < t) (c z : ℝ) :
    E 7 (g c) t z + t^7 * ((31/625)*X8 t z c) =
      F8 t z (ψ t) (ψ' t) c / (625/2) := by
  unfold E F8
  rw [deriv_g ht]
  unfold g D
  ring

end BoundaryArea.Eight
