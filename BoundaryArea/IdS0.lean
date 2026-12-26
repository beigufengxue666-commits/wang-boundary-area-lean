import BoundaryArea.Poly8
import BoundaryArea.BlockS0

namespace BoundaryArea.Eight
open Cert
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
theorem identityS0 (x y : ℝ) :
    Ps x (x*y) = (x-(x*y))^2 * val x y polyS0 := by
  unfold Ps Fs Ys W
  simp only [polyS0, val, ev, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, zero_add]
  ring

end BoundaryArea.Eight
