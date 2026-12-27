import Eight.LongA
import Eight.Residual

noncomputable section
namespace BoundaryArea.Eighth
open Set Packed Packed.Block
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem substLongA (u v : ℝ) :
    lRes (1-u) (1-u*v) = u^2 * poly LongA.neg LongA.pos u v := by
  simp only [poly,LongA.neg,LongA.pos,sum_val,atom_val,Nat.cast_ofNat]
  unfold lRes lFree lMass denH xiH costL anglePoly
  ring

theorem boundLongA {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ lRes (1-u) (1-u*v) := by
  rw [substLongA]
  have hp := LongA.nonneg hu hv
  have hh := hu.1
  positivity

end BoundaryArea.Eighth
end
