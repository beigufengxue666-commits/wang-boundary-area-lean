import BoundaryArea.PolarFrame

/-! 将固定欧氏正交基映到初始度量正交标架。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {θ : U} {u : Fin m → U} {v : E} {e : Fin m → E}

variable [FiniteDimensional ℝ U] {G : Form E}

theorem align_inner (hd : Module.finrank ℝ U = m)
    (ho : Ortho (innerSL ℝ) u) (hg : Ortho G e) (a b : U) :
    G (align u e a) (align u e b) = inner ℝ a b := by
  have hh (z : U) : align u e z = assemble e (projected u z) := by
    conv => lhs; rw [ortho_expand hd ho z]
    simp only [assemble,map_sum,map_smul,align_axis ho]
    rfl
  rw [hh,hh,ortho_pair hg]
  change projected u a ⬝ᵥ projected u b = innerSL ℝ a b
  conv => rhs; rw [ortho_expand hd ho a,ortho_expand hd ho b,ortho_pair ho]
  rfl

theorem aligned_equiv [FiniteDimensional ℝ E] (hd : Module.finrank ℝ U = m)
    (hd' : Module.finrank ℝ E = m) (ho : Ortho (innerSL ℝ) u) (hg : Ortho G e) :
    ∃ L : U ≃L[ℝ] E, (∀ i, L (u i) = e i) ∧ ∀ a b, G (L a) (L b) = inner ℝ a b := by
  let A := align u e
  have hi : Function.Injective A.toLinearMap := by
    intro a b h
    have h₀ : A (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have he := align_inner hd ho hg (a-b) (a-b)
    change G (A (a-b)) (A (a-b)) = inner ℝ (a-b) (a-b) at he
    rw [h₀,map_zero,real_inner_self_eq_norm_sq] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans hd'.symm)).mp hi
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,
    align_axis ho e,align_inner hd ho hg⟩

end BoundaryArea.LC
