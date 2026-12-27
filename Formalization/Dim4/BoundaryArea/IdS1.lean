import BoundaryArea.Poly8
import BoundaryArea.BlockS1

namespace BoundaryArea.Eight
open Cert
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
theorem identityS1 (x y : ℝ) :
    Ps (x*y) x = ((x*y)-x)^2 * val x y polyS1 := by
  unfold Ps Fs Ys W
  simp only [polyS1, val, ev, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, zero_add]
  ring

end BoundaryArea.Eight
