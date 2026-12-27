import Eight.ShortA
import Eight.Residual

noncomputable section
namespace BoundaryArea.Eighth
open Set Packed Packed.Block
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem substShortA (u v : ℝ) :
    sRes u (u*v) = (u-u*v)^2 * u^3 * poly ShortA.neg ShortA.pos u v := by
  simp only [poly,ShortA.neg,ShortA.pos,sum_val,atom_val,Nat.cast_ofNat]
  unfold sRes sFree sMass den xi costS anglePoly
  ring

theorem boundShortA {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ sRes u (u*v) := by
  rw [substShortA]
  have hp := ShortA.nonneg hu hv
  have hh := hu.1
  positivity

end BoundaryArea.Eighth
end
