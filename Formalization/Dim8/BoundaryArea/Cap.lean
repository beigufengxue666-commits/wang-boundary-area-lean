import BoundaryArea.Hemisphere
import Mathlib.Tactic.Ring

/-! 球面与切超平面间的投影。在半径 1/2 的球冠内有统一逆 Lipschitz 常数。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Angle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Plane (x : UnitDir E) := (ℝ ∙ (x:E))ᗮ

omit [InnerProductSpace ℝ E] in
theorem unit (x : UnitDir E) : ‖(x:E)‖ = 1 := by
  simp

theorem self (x : UnitDir E) : inner ℝ (x:E) (x:E) = 1 := by
  rw [real_inner_self_eq_norm_sq,unit,one_pow]

def drop (x y : UnitDir E) : Plane x :=
  ⟨(y:E) - inner ℝ (y:E) (x:E) • (x:E), mem_orthogonal_singleton_iff_inner_left.mpr (by
    rw [inner_sub_left,real_inner_smul_left,self,mul_one,sub_self])⟩

theorem drop_dist (x y z : UnitDir E) :
    dist (drop x y) (drop x z) ^ 2 =
      dist y z ^ 2 - (inner ℝ ((y:E)-(z:E)) (x:E)) ^ 2 := by
  change dist ((y:E) - inner ℝ (y:E) (x:E) • (x:E))
    ((z:E) - inner ℝ (z:E) (x:E) • (x:E)) ^ 2 =
    dist (y:E) (z:E) ^ 2 - _
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm,← sub_smul,← inner_sub_left,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,unit,real_inner_smul_right,mul_one,sq_abs]
  ring

theorem drop_lip (x : UnitDir E) : LipschitzWith 1 (drop x) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [NNReal.coe_one,one_mul]
  apply le_of_sq_le_sq _ dist_nonneg
  rw [drop_dist]
  exact sub_le_self _ (sq_nonneg _)

theorem dot_dist (x y : UnitDir E) : dist y x ^ 2 = 2 - 2 * inner ℝ (y:E) (x:E) := by
  change dist (y:E) (x:E) ^ 2 = _
  rw [dist_eq_norm,norm_sub_sq_real,unit,unit]
  ring

theorem drop_lower (x : UnitDir E) (y : UnitDir E) (hy : y ∈ ball x (1/2))
    (z : UnitDir E) (hz : z ∈ ball x (1/2)) :
    dist y z ≤ (2:ℝ≥0) * dist (drop x y) (drop x z) := by
  have h : 2 * inner ℝ ((y:E)-(z:E)) (x:E) =
      (dist z x - dist y x) * (dist z x + dist y x) := by
    rw [inner_sub_left,mul_comm (dist z x - _),← sq_sub_sq]
    linarith only [dot_dist x y,dot_dist x z]
  have hl : |2 * inner ℝ ((y:E)-(z:E)) (x:E)| ≤ dist y z := by
    rw [h,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have h₁ := abs_dist_sub_le z y x
    rw [dist_comm z y] at h₁
    exact (mul_le_mul h₁ (show dist z x + dist y x ≤ 1 by
      linarith only [mem_ball.mp hz,mem_ball.mp hy]) (by positivity) dist_nonneg).trans_eq (mul_one _)
  norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,drop_dist]
  nlinarith only [sq_le_sq' (abs_le.mp hl).1 (abs_le.mp hl).2,sq_nonneg (dist y z)]

end BoundaryArea.Angle
