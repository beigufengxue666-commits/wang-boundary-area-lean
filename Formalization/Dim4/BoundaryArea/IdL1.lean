import BoundaryArea.Poly8
import BoundaryArea.BlockL1

namespace BoundaryArea.Eight
open Cert
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
theorem identityL1 (x y : ℝ) :
    Pl (1-(x*y)) (1-x) = val x y polyL1 := by
  unfold Pl Fl Yl W
  simp only [polyL1, val, ev, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, zero_add]
  ring

end BoundaryArea.Eight
