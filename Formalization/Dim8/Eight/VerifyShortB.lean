import Eight.ShortB
import Eight.Residual

noncomputable section
namespace BoundaryArea.Eighth
open Set Packed Packed.Block
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem substShortB (u v : ℝ) :
    sRes (u*v) u = (u*v-u)^2 * u^3 * poly ShortB.neg ShortB.pos u v := by
  simp only [poly,ShortB.neg,ShortB.pos,sum_val,atom_val,Nat.cast_ofNat]
  unfold sRes sFree sMass den xi costS anglePoly
  ring

theorem boundShortB {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ sRes (u*v) u := by
  rw [substShortB]
  have hp := ShortB.nonneg hu hv
  have hh := hu.1
  positivity

end BoundaryArea.Eighth
end
