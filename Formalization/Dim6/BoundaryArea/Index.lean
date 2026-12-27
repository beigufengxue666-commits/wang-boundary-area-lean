import BoundaryArea.Variation
import BoundaryArea.LinearIVP

/-! 横向标架中的指标型。由 Jacobi 方程将含 Jacobi 场的指标型精确化成边界项。 -/
noncomputable section
open Set Matrix MeasureTheory
namespace BoundaryArea.Radial
variable {m : ℕ} {L s : ℝ}

structure Field (m : ℕ) where
  y : ℝ → Coeff m
  dy : ℝ → Coeff m
  diff : ∀ t, HasDerivAt y (dy t) t
  cont : Continuous dy

lemma dot_deriv {x y : ℝ → Coeff m} {a b : Coeff m} (hx : HasDerivAt x a s)
    (hy : HasDerivAt y b s) :
    HasDerivAt (fun t => x t ⬝ᵥ y t) (a ⬝ᵥ y s + x s ⬝ᵥ b) s := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp hx i).fun_mul (hasDerivAt_pi.mp hy i)

lemma dot_cont {x y : ℝ → Coeff m} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => x t ⬝ᵥ y t) := by
  simp only [dotProduct]
  exact continuous_finset_sum Finset.univ fun i _ =>
    (continuous_apply i |>.comp hx).mul (continuous_apply i |>.comp hy)

namespace Variation
variable (v : Variation m L)
def field (u : Coeff m) : Field m where
  y := fun t => v.J t *ᵥ u
  dy := fun t => v.V t *ᵥ u
  diff := fun t => (v.dJ t).action u
  cont := continuous_iff_continuousAt.mpr fun t => ((v.dV t).action u).continuousAt

def index (a b : ℝ) (X Y : Field m) : ℝ :=
  ∫ t in a..b, X.dy t ⬝ᵥ Y.dy t - (v.K t *ᵥ X.y t) ⬝ᵥ Y.y t

theorem parts (hs : s ∈ Icc 0 L) (u : Coeff m) (Y : Field m) (hY : Y.y 0 = 0) :
    v.index 0 s (v.field u) Y = v.V s *ᵥ u ⬝ᵥ Y.y s := by
  let g : ℝ → ℝ := fun t => (v.W t *ᵥ u) ⬝ᵥ Y.y t + (v.V t *ᵥ u) ⬝ᵥ Y.dy t
  have hg : Continuous g := by
    apply Continuous.add
    · exact dot_cont (continuous_iff_continuousAt.mpr fun t => ((v.dW t).action u).continuousAt)
        (continuous_iff_continuousAt.mpr fun t => (Y.diff t).continuousAt)
    · exact dot_cont (v.field u).cont Y.cont
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt (fun r => (v.V r *ᵥ u) ⬝ᵥ Y.y r) (g t) t :=
    fun t _ => dot_deriv ((v.dV t).action u) (Y.diff t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable 0 s)
  rw [hY,dotProduct_zero,sub_zero] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hs.1] at ht
  change (v.V t *ᵥ u) ⬝ᵥ Y.dy t - (v.K t *ᵥ (v.J t *ᵥ u)) ⬝ᵥ Y.y t = g t
  dsimp only [g]
  rw [v.ode t (Icc_subset_Icc_right hs.2 ht),neg_mulVec,← mulVec_mulVec,
    neg_dotProduct,sub_eq_add_neg,add_comm]

end Variation
end BoundaryArea.Radial
