import BoundaryArea.Density
import BoundaryArea.Factor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # 普通 Jacobi 初值方程到径向密度比较所用的标架
以积分定义除以 s 的延拓，在 s = 0 也验证导数条件。 -/
noncomputable section
open Set Matrix Filter Topology
namespace BoundaryArea.Radial
variable {m : ℕ} {L : ℝ}

/-- J 的前 3 阶导数为 V、W、Z。几何方程只要求在闭区间成立。
    区间外的函数是沿曲线的光滑延拓，不需在外部满足 Jacobi 方程。 -/
structure Variation (m : ℕ) (L : ℝ) where
  J : ℝ → Mat m
  V : ℝ → Mat m
  W : ℝ → Mat m
  Z : ℝ → Mat m
  K : ℝ → Mat m
  dJ : ∀ s, MD J (V s) s
  dV : ∀ s, MD V (W s) s
  dW : ∀ s, MD W (Z s) s
  cZ : ∀ i j, Continuous (fun s => Z s i j)
  cK : ∀ i j, ContinuousOn (fun s => K s i j) (Icc 0 L)
  zero : J 0 = 0
  speed : V 0 = 1
  ode : ∀ s ∈ Icc 0 L, W s = -(K s * J s)
  symm : ∀ s ∈ Icc 0 L, (K s)ᵀ = K s

namespace Variation
variable (v : Variation m L)

def A (s : ℝ) : Mat m := fun i j => divide (fun t => v.V t i j) s
def B (s : ℝ) : Mat m := fun i j => divideD (fun t => v.W t i j) s
def C (s : ℝ) : Mat m := fun i j => divideDD (fun t => v.Z t i j) s

theorem initial : v.A 0 = 1 := by
  ext i j
  change divide (fun t => v.V t i j) 0 = _
  rw [divide_zero,v.speed]

theorem jac (s : ℝ) : v.J s = s • v.A s := by
  ext i j
  have h := factor (fun t => v.dJ t i j)
    (continuous_iff_continuousAt.mpr (fun t => (v.dV t i j).continuousAt)) s
  rw [v.zero,Matrix.zero_apply,sub_zero] at h
  exact h

theorem first (s : ℝ) : MD v.A (v.B s) s :=
  fun i j => divide_deriv (fun t => v.dV t i j)
    (continuous_iff_continuousAt.mpr (fun t => (v.dW t i j).continuousAt)) s

theorem second (s : ℝ) : MD v.B (v.C s) s :=
  fun i j => divideD_deriv (fun t => v.dW t i j) (v.cZ i j) s

theorem velocity (s : ℝ) : v.V s = v.A s + s • v.B s := by
  ext i j
  have h := v.dJ s i j
  have he : (fun t => v.J t i j) = (fun t => t * v.A t i j) :=
    funext (fun t => congrArg (fun M : Mat m => M i j) (v.jac t))
  rw [he] at h
  have hh := h.unique ((hasDerivAt_id' s).fun_mul (v.first s i j))
  simpa only [one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hh

theorem accel (s : ℝ) (i j : Fin m) :
    v.W s i j = 2*v.B s i j + s*v.C s i j := by
  have h := v.dV s i j
  have he : (fun t => v.V t i j) = (fun t => v.A t i j + t * v.B t i j) :=
    funext (fun t => congrArg (fun M : Mat m => M i j) (v.velocity t))
  rw [he] at h
  have hh := h.unique ((v.first s i j).fun_add
    ((hasDerivAt_id' s).fun_mul (v.second s i j)))
  linarith only [hh]

theorem normalized_ode (s : ℝ) (hs : s ∈ Ioc 0 L) :
    v.C s = (-(2/s)) • v.B s - v.K s * v.A s := by
  ext i j
  have h := v.accel s i j
  rw [v.ode s (Ioc_subset_Icc_self hs),v.jac,Matrix.mul_smul,
    Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at h
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hp := hs.1
  field_simp
  linarith only [h]

def frame (h : ∀ s ∈ Ioc 0 L, (v.J s).det ≠ 0) : Frame m L where
  A := v.A
  B := v.B
  K := v.K
  init := v.initial
  regular := by
    intro s hs
    rcases hs.1.eq_or_lt with hh|hh
    · rw [← hh,v.initial,Matrix.det_one]
      exact one_ne_zero
    · have hj := h s ⟨hh,hs.2⟩
      rw [v.jac,Matrix.det_smul] at hj
      exact right_ne_zero_of_mul hj
  first := fun s _ => v.first s
  secondZero := ⟨v.C 0,v.second 0⟩
  second := fun s hs => (v.normalized_ode s hs) ▸ v.second s
  curvatureSymm := fun s hs => v.symm s (Ioc_subset_Icc_self hs)

theorem original_jac (h : ∀ s ∈ Ioc 0 L, (v.J s).det ≠ 0) (s : ℝ) :
    (v.frame h).jac s = v.J s := (v.jac s).symm

end Variation
end BoundaryArea.Radial
