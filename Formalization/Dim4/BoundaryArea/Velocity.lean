import BoundaryArea.Variation
import BoundaryArea.LinearIVP
import BoundaryArea.Exit

/-! Jacobi 场若在正时刻消失，其导数不可能也消失。
端点微分非奇异时可由分块等式排除端点共轭，无需预先知道行列式符号。 -/
noncomputable section
open Set Matrix
namespace BoundaryArea
open Radial

theorem ExitBlocks.regular {m : ℕ} {b : ℝ} {J D : Mat m} (h : ExitBlocks b J D)
    (hb : 0 < b) (hd : D.det ≠ 0) : J.det ≠ 0 := by
  intro he
  have hzero := h.det hb (le_of_eq he.symm)
  rw [he,zero_div,abs_eq_zero] at hzero
  exact hd hzero

namespace Radial.Variation
variable {m : ℕ} {L : ℝ} (v : Variation m L)

theorem velocity_nonzero {s : ℝ} (hs : s ∈ Ioc 0 L) {u : Coeff m} (hu : u ≠ 0)
    (hj : v.J s *ᵥ u = 0) : v.V s *ᵥ u ≠ 0 := by
  intro hz
  let f : ℝ → State m := fun t => (v.J t *ᵥ u, v.V t *ᵥ u)
  have hsub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2
  have dh : ∀ t ∈ Icc 0 s, HasDerivAt f (system (v.K t) (f t)) t := by
    intro t ht
    have ha := ((v.dJ t).action u).prodMk ((v.dV t).action u)
    rw [v.ode t (hsub ht),neg_mulVec,← mulVec_mulVec] at ha
    exact ha
  have he : f s = 0 := Prod.ext hj hz
  have hi := congrArg Prod.snd (zero_state hs.1.le (fun i j => (v.cK i j).mono hsub) dh he)
  change v.V 0 *ᵥ u = 0 at hi
  rw [v.speed,one_mulVec] at hi
  exact hu hi

end Radial.Variation
end BoundaryArea
