import Eight.LongB
import Eight.Residual

noncomputable section
namespace BoundaryArea.Eighth
open Set Packed Packed.Block
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem substLongB (u v : ℝ) :
    lRes (1-u*v) (1-u) = u^2 * poly LongB.neg LongB.pos u v := by
  simp only [poly,LongB.neg,LongB.pos,sum_val,atom_val,Nat.cast_ofNat]
  unfold lRes lFree lMass denH xiH costL anglePoly
  ring

theorem boundLongB {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ lRes (1-u*v) (1-u) := by
  rw [substLongB]
  have hp := LongB.nonneg hu hv
  have hh := hu.1
  positivity

end BoundaryArea.Eighth
end
