import BoundaryArea.Index

/-! 变分场的极化。在折点两边分别展开能量二阶导数的积分。 -/
noncomputable section
open Set Matrix MeasureTheory
namespace BoundaryArea.Radial.Variation
variable {m : ℕ} {L s a b : ℝ} (v : Variation m L)

def term (X Y : Field m) (t : ℝ) :=
  X.dy t ⬝ᵥ Y.dy t - (v.K t *ᵥ X.y t) ⬝ᵥ Y.y t

def squareTerm (t : ℝ) (y z : Coeff m) := z ⬝ᵥ z - (v.K t *ᵥ y) ⬝ᵥ y

theorem term_integrable (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (X Y : Field m) :
    IntervalIntegrable (v.term X Y) volume a b := by
  have hc : ContinuousOn (v.term X Y) (Icc 0 L) := by
    have hx : Continuous X.y := continuous_iff_continuousAt.mpr fun t => (X.diff t).continuousAt
    have hy : Continuous Y.y := continuous_iff_continuousAt.mpr fun t => (Y.diff t).continuousAt
    apply (dot_cont X.cont Y.cont).continuousOn.sub
    have hk : ContinuousOn (fun t => v.K t *ᵥ X.y t) (Icc 0 L) := by
      apply continuousOn_pi.mpr
      intro i
      change ContinuousOn (fun t => ∑ j, v.K t i j * X.y t j) _
      exact continuousOn_finset_sum Finset.univ fun j _ =>
        (v.cK i j).mul ((continuous_apply j).comp hx).continuousOn
    simp only [dotProduct]
    exact continuousOn_finset_sum Finset.univ fun j _ =>
      ((continuousOn_pi.mp hk) j).mul ((continuous_apply j).comp hy).continuousOn
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hc.mono (Icc_subset_Icc ha hb)

theorem expand (ht : s ∈ Icc 0 L) (X Y : Field m) (q : ℝ) :
    v.squareTerm s (X.y s + q • Y.y s) (X.dy s + q • Y.dy s) =
    v.term X X s + 2*q * v.term X Y s + q^2 * v.term Y Y s := by
  have he : (v.K s *ᵥ Y.y s) ⬝ᵥ X.y s = (v.K s *ᵥ X.y s) ⬝ᵥ Y.y s := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,v.symm s ht]
  simp only [squareTerm,term,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,he,dotProduct_comm (Y.dy s) (X.dy s)]
  ring

theorem expansion {d e : ℝ → ℝ} (hs : s ∈ Ioo 0 L) (X Y : Field m) (q : ℝ)
    (hd : ∀ t ∈ Icc 0 s, d t = v.squareTerm t (X.y t + q • Y.y t) (X.dy t + q • Y.dy t))
    (he : ∀ t ∈ Icc s L, e t = v.squareTerm t (q • Y.y t) (q • Y.dy t)) :
    (∫ t in (0:ℝ)..s, d t) + (∫ t in s..L, e t) =
      v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y := by
  have hf := v.term_integrable le_rfl hs.1.le hs.2.le
  have hg := v.term_integrable hs.1.le hs.2.le le_rfl
  have h₁ : EqOn d (fun t => v.term X X t + 2*q*v.term X Y t + q^2*v.term Y Y t)
      (uIcc 0 s) := by
    rw [uIcc_of_le hs.1.le]
    exact fun t ht => (hd t ht).trans (v.expand (Icc_subset_Icc_right hs.2.le ht) X Y q)
  have h₂ : EqOn e (fun t => q^2*v.term Y Y t) (uIcc s L) := by
    rw [uIcc_of_le hs.2.le]
    intro t ht
    rw [he t ht]
    simp only [squareTerm,term,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_add ((hf X X).add ((hf X Y).const_mul (2*q)))
      ((hf Y Y).const_mul (q^2)),
    intervalIntegral.integral_add (hf X X) ((hf X Y).const_mul (2*q)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,add_assoc (_ + _),← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hf Y Y) (hg Y Y)]
  rfl

end BoundaryArea.Radial.Variation
