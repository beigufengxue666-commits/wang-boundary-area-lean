import BoundaryArea.WallStretch
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! 对任意要求的阶数，选取互异的负伸缩因子，利用 Vandermonde 可逆性解矩条件。 -/
noncomputable section
open Matrix
namespace BoundaryArea.LC.Wall

theorem weights (n : ℕ) :
    ∃ a w : Fin (n+1) → ℝ, (∀ i, a i < 0) ∧ Moments a w n := by
  let a := fun i : Fin (n+1) => -((i.val : ℝ) + 1)
  have ha : Function.Injective a := by
    intro i j he
    have hh : (i.val : ℝ) = (j.val : ℝ) :=
      add_right_cancel (neg_injective he : (i.val : ℝ) + 1 = (j.val : ℝ) + 1)
    exact Fin.ext (by exact_mod_cast hh)
  have hu : IsUnit (vandermonde a) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha))
  obtain ⟨w,hw⟩ := (vecMul_surjective_iff_isUnit.mpr hu) (fun _ => (1:ℝ))
  refine ⟨a,w,fun i => neg_neg_of_pos (by positivity),?_⟩
  intro k hk
  exact congrFun hw (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (n+1))

end BoundaryArea.LC.Wall
