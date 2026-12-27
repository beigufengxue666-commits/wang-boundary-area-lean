import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! # 八维两个清分母的多项式。长弦变量为 r=1/t。 -/
noncomputable section
namespace BoundaryArea.Eight

def W (z : ℝ) := 5+2*z^2-10*z^4-10*z^6+21*z^8
def Ys (t z : ℝ) := 7*z^2-11*t^3*z+12*t^4*z^2+2*t^4+4*t^3*z^3
def Yl (r z : ℝ) := 7*r^4*z^2-11*r*z+12*z^2+2+4*r*z^3

def Fs (t z : ℝ) :=
  (625+31*(4*t^2*(1-z^2)-7*(1-2*t^2)^2))*t^7*z^2 +
  (7*t^2*z-(12*z^2+2)*t^3)*(10+28*t^2+52*t^4+28*t^6-62*t^8) +
  (z-z^3)*t^2*(-56*t^2-40+56*t^6-248*t^8)

def Fl (r z : ℝ) :=
  (625*r^4+31*(4*r^2*(1-z^2)-7*(r^2-2)^2))*z^2 +
  (7*r*z-12*z^2-2)*r^2*(56*r^2-288*r*(1-r)+972*(1-r)^2) +
  (z-z^3)*r^3*(-288*r+1944*(1-r))

def Ps (t z : ℝ) :=
  (z^2*(56*z*W z - 4*(W z-W t+7*(z-t))^2 - 24*(t-z)^2) - 28*Fs t z)*Ys t z -
  868*t^7*(7*z-2*t+2*t*z^2)^2*(t-z)^2

def Pl (r z : ℝ) :=
  (z^2*(56*r^11*(W z-8*(1-z)) - 24*r^9*(1-r*z)^2) - 28*Fl r z)*Yl r z -
  868*r^4*(7*r*z-2+2*z^2)^2*(1-r*z)^2

end BoundaryArea.Eight
