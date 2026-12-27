import BoundaryArea.Contact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! 能量局部极小迫使二次型的零向量与所有测试场正交。 -/
noncomputable section
open Filter Topology
namespace BoundaryArea.Radial
def SecondAtMinimum (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, IsLocalMin f 0 ∧ (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t) ∧
    HasDerivAt (deriv f) r 0

theorem SecondAtMinimum.nonneg {r : ℝ} (h : SecondAtMinimum r) : 0 ≤ r := by
  obtain ⟨f,hl,hd,hh⟩ := h
  exact Intrinsic.minimum_second hl hd hh

theorem index_kernel {a b c : ℝ} (h : ∀ q : ℝ, SecondAtMinimum (a + 2*q*b + q^2*c))
    (ha : a = 0) : b = 0 := by
  subst a
  have hp : IsLocalMin (fun q : ℝ => 2*q*b + q^2*c) 0 := by
    apply Filter.Eventually.of_forall
    intro q
    simpa using (h q).nonneg
  have hq := (((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)).mul_const b).fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)
  have he := hq.deriv
  change deriv (fun q : ℝ => 2*q*b + q^2*c) 0 = _ at he
  rw [hp.deriv_eq_zero] at he
  norm_num at he
  linarith

end BoundaryArea.Radial
