import BoundaryArea.Poly8
import BoundaryArea.BlockL0

namespace BoundaryArea.Eight
open Cert
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
theorem identityL0 (x y : ℝ) :
    Pl (1-x) (1-(x*y)) = val x y polyL0 := by
  unfold Pl Fl Yl W
  simp only [polyL0, val, ev, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, zero_add]
  ring

end BoundaryArea.Eight
