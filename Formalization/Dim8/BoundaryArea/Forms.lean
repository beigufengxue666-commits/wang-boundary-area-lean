import BoundaryArea.Shape
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# 在原度量的正交标架中写出第二基本形式
C 为任意对称双线性型。用归一化度量下的单位标架表示时，矩阵为原矩阵除以 k。
-/
noncomputable section
open Matrix
namespace BoundaryArea
open Radial

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ} (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e : Fin m → E)

def entries : Mat m := fun i j => C (e i) (e j)

theorem entries_eval (hs : ∀ x y, C x y = C y x) (v : Fin m → ℝ) :
    v ⬝ᵥ (entries C e *ᵥ v) =
      C (∑ i, v i • e i) (∑ i, v i • e i) := by
  simp only [dotProduct, mulVec, entries, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs (e j) (e i)]
  ring

theorem convex_of_lower (hk : 0 < k) (ho : Orthonormal ℝ e)
    (hs : ∀ x y, C x y = C y x) (hc : ∀ x, k*‖x‖^2 ≤ C x x) :
    ConvexForm (k⁻¹ • entries C e) := by
  constructor
  · ext i j
    change k⁻¹ * C (e j) (e i) = k⁻¹ * C (e i) (e j)
    rw [hs (e j) (e i)]
  · intro v
    let X := ∑ i, v i • e i
    have hv : v ⬝ᵥ v = ‖X‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold X
      rw [ho.inner_sum]
      simp [dotProduct]
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,entries_eval C e hs,hv]
    exact (le_inv_mul_iff₀ hk).mpr (hc X)

theorem entries_rigid (hk : 0 < k) (ho : Orthonormal ℝ e)
    (hs : ∀ x y, C x y = C y x) (hc : ∀ x, k*‖x‖^2 ≤ C x x)
    (ht : (entries C e).trace = k*m) : entries C e = k • (1 : Mat m) := by
  have hn : (k⁻¹ • entries C e).trace = (m : ℝ) := by
    rw [trace_smul,smul_eq_mul,ht,inv_mul_cancel_left₀ hk.ne']
  have hr := (convex_of_lower C e hk ho hs hc).rigid hn
  rw [← hr,smul_inv_smul₀ hk.ne']

end BoundaryArea
