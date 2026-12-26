import BoundaryArea.Semiconcave
import BoundaryArea.LinearIVP

/-! 四维常权时的截断场。b 只在截断函数可能非零处需要有正下界。 -/
noncomputable section
open Matrix Set
namespace BoundaryArea.Weak
open Radial

structure Jet where
  b : ℝ
  V : Coeff 3
  H : Mat 3
  unit : V ⬝ᵥ V + b^2 = 1

namespace Jet
variable (a : Jet) {c K r L₀ : ℝ}

def div : ℝ := (1/(2*a.b))*a.H.trace +
    (1/(2*a.b^3))*(a.V ⬝ᵥ (a.H *ᵥ a.V))

theorem vsmall : a.V ⬝ᵥ a.V ≤ 1 := by linarith only [a.unit,sq_nonneg a.b]

theorem dot_le {W : Coeff 3} (h : W ⬝ᵥ W ≤ 1) : |W ⬝ᵥ a.V| ≤ 1 := by
  have hp (Z : Coeff 3) : 0 ≤ Z ⬝ᵥ Z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₁ := hp (W + a.V)
  have h₂ := hp (W - a.V)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,dotProduct_comm a.V W]
    at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁,h,a.vsmall],by linarith only [h₂,h,a.vsmall]⟩

def major (K c : ℝ) := (1/(2*c))*(3*K) + (1/(2*c^3))*K

theorem bound (hK : 0 ≤ K) (hc : 0 < c) (hb : c ≤ a.b)
    (hh : Upper a.H K) : a.div ≤ major K c := by
  have hp := hc.trans_le hb
  have ht : a.H.trace ≤ 3*K := by simpa using hh.trace
  have hv := (hh a.V).trans (mul_le_of_le_one_right hK a.vsmall)
  unfold div major
  exact add_le_add
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)))
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) hK))

theorem flux_bound {A δ z : ℝ} {W : Coeff 3} (hp : 0 < δ) (hc : 0 < a.b)
    (ha : 0 ≤ A) (hr : δ/2 ≤ r) (hb : r ≤ L₀*a.b)
    (hw : W ⬝ᵥ W ≤ 1) (hz : |z| ≤ A/δ) :
    |z * (W ⬝ᵥ a.V) / (2*a.b)| ≤ (A*L₀)*δ/δ^3 := by
  rw [abs_div,abs_mul,abs_of_pos (show 0 < 2*a.b by positivity)]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul hz (a.dot_le hw) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_one]
  have h₁ : δ ≤ 2*(L₀*a.b) := by linarith only [hr,hb]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha
  field_simp
  linarith only [h₂]

end Jet
end BoundaryArea.Weak
