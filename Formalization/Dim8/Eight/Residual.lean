import Eight.Angular

/-! 多项式余项的紧凑写法。长弦时 h=1/t，乘以 t 的负幂后消去全部分母。 -/
noncomputable section
namespace BoundaryArea.Eighth
open Set
set_option maxHeartbeats 2200000

def costS (t z : ℝ) := (anglePoly z - anglePoly t + 7*(z-t))^2/14
def costL (z : ℝ) := (1-z)*(8-anglePoly z)

def den (t z : ℝ) := 7*z^2-11*t^3*z+12*t^4*z^2+2*t^4+4*t^3*z^3
def xi (t z : ℝ) := 7*z/2-t+t*z^2

def sMass (t z : ℝ) :=
  (7*z/2-t*(6*z^2+1))*t^2*(10+28*t^2+52*t^4+28*t^6-62*t^8) +
  (z-z^3)/2*t^2*(-40-56*t^2+56*t^6-248*t^8)

def sFree (t z : ℝ) :=
  z^2 * (z*anglePoly z - costS t z - 3/7*(t-z)^2 -
    t^7*(625/2+31/2*(4*t^2*(1-z^2)-7*(1-2*t^2)^2))) - sMass t z

def sRes (t z : ℝ) := 56*(sFree t z*den t z - 62*t^7*(t-z)^2*(xi t z)^2)

def denH (h z : ℝ) := 7*z^2*h^4-11*h*z+12*z^2+2+4*h*z^3
def xiH (h z : ℝ) := 7*z*h/2-1+z^2

def lMass (h z : ℝ) :=
  (7*h*z/2-(6*z^2+1))*h^2*(56*h^2-288*h*(1-h)+972*(1-h)^2) +
  (z-z^3)/2*h^3*(-288*h+1944*(1-h))

def lFree (h z : ℝ) :=
  z^2 * (h^11*(z*anglePoly z - costL z) - 3/7*h^9*(1-h*z)^2 -
    (625/2*h^4+31/2*(4*h^2*(1-z^2)-7*(h^2-2)^2))) - lMass h z

def lRes (h z : ℝ) := 56*(lFree h z*denH h z - 62*h^4*(1-h*z)^2*(xiH h z)^2)

theorem den_pos {t z : ℝ} (ht : 0 < t) (hz : 0 < z) : 0 < den t z := by
  have ha : 0 ≤ (4*t^2-11*t*z)^2 := sq_nonneg _
  have hb : 0 ≤ z^2*(192*t^2-121)^2 := by positivity
  have hc : 0 < z^2 := by positivity
  have hd : 0 < t^3*z^3 := by positivity
  unfold den
  linarith only [ha,hb,hc,hd]

theorem costS_pair (t a b : ℝ) :
    a*anglePoly a + b*anglePoly b ≤
    a*anglePoly b + b*anglePoly a + costS t a + costS t b := by
  unfold costS
  linarith only [sq_nonneg (anglePoly a+anglePoly b-2*anglePoly t+7*(a+b-2*t)),
    sq_nonneg (anglePoly a-anglePoly b-7*(a-b))]

theorem angle_le {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) : anglePoly z ≤ 8 := by
  have h₂ : z^2 ≤ 1 := by nlinarith [h.1,h.2]
  have h₄ : z^4 ≤ 1 := by nlinarith [sq_nonneg z]
  have h₆ : z^6 ≤ 1 := by nlinarith [mul_le_mul h₂ h₄ (by positivity) zero_le_one]
  have h₈ : z^8 ≤ z^6 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ z^6 by positivity)]
  unfold anglePoly
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ z^4 by positivity)]

theorem costL_pair {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*anglePoly a + b*anglePoly b ≤
    a*anglePoly b + b*anglePoly a + costL a + costL b := by
  unfold costL
  linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (angle_le hb)),
    mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr (angle_le ha))]

end BoundaryArea.Eighth
end
