import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 沿射线的矩阵微分

在平行正交标架中逐项求导。行列式的微分从 Leibniz 公式推导，
没有把密度的微分方程作为额外输入。
-/

noncomputable section
open Matrix Set Filter Topology
open scoped BigOperators

namespace BoundaryArea.Radial
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
variable {m : ℕ}

/-- 实参数矩阵曲线的逐项导数。 -/
def MD (A : ℝ → Mat m) (B : Mat m) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => A t i j) (B i j) s

variable {A B : ℝ → Mat m} {a b : Mat m} {s : ℝ}

theorem MD.transpose (h : MD A a s) : MD (fun r => (A r)ᵀ) aᵀ s :=
  fun i j => h j i

theorem MD.sub (ha : MD A a s) (hb : MD B b s) :
    MD (fun r => A r - B r) (a-b) s :=
  fun i j => (ha i j).fun_sub (hb i j)

theorem MD.mul (ha : MD A a s) (hb : MD B b s) :
    MD (fun r => A r * B r) (a * B s + A s * b) s := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (ha i k).fun_mul (hb k j))

theorem MD.const_mul (ha : MD A a s) (c : Mat m) :
    MD (fun r => c * A r) (c * a) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun k _ => (ha k j).const_mul (c i k))

theorem MD.trace (ha : MD A a s) :
    HasDerivAt (fun r => (A r).trace) a.trace s := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum (fun i _ => ha i i)

theorem MD.unique (ha : MD A a s) (hb : MD A b s) : a = b := by
  ext i j
  exact (ha i j).unique (hb i j)


/-- 将一个因子和其余因子分离。 -/
private theorem product_update (M N : Mat m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (∏ j ∈ Finset.univ.erase i, M j (σ j)) * N i (σ i) =
    ∏ j, M.updateRow i (N i) j (σ j) := by
  rw [← Finset.prod_erase_mul _ (fun j => M.updateRow i (N i) j (σ j)) (Finset.mem_univ i)]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by
      simp [(Finset.mem_erase.mp hj).1]
  · simp

private theorem detRows (M : Mat m) :
    M.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using Matrix.det_apply' Mᵀ

/-- det 的导数是依次替换一行再求和。 -/
theorem MD.det_rows (ha : MD A a s) :
    HasDerivAt (fun r => (A r).det) (∑ i, ((A s).updateRow i (a i)).det) s := by
  have hp (σ : Equiv.Perm (Fin m)) :
      HasDerivAt (fun r => ∏ j, A r j (σ j))
        (∑ i, (∏ j ∈ Finset.univ.erase i, A s j (σ j)) * a i (σ i)) s := by
    exact HasDerivAt.fun_finset_prod (f := fun j r => A r j (σ j)) (f' := fun i => a i (σ i))
      (fun j _ => ha j (σ j))
  have H := HasDerivAt.fun_sum (u := Finset.univ)
    (fun σ _ => (hp σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  simp_rw [detRows]
  refine H.congr_deriv ?_
  simp_rw [Finset.mul_sum, product_update]
  rw [Finset.sum_comm]

theorem MD.det_trace (ha : MD A a s) (R : Mat m) (hR : a = R * A s) :
    HasDerivAt (fun r => (A r).det) (R.trace * (A s).det) s := by
  refine ha.det_rows.congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : a i = ∑ k, R i k • (A s) k := by
    funext j
    simp [hR, Matrix.mul_apply, Finset.sum_apply]
  rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]

/-- 常数向量替换某一行后，其导数在该行为零。 -/
theorem MD.update (ha : MD A a s) (j : Fin m) (v : Fin m → ℝ) :
    MD (fun r => (A r).updateRow j v) (a.updateRow j 0) s := by
  intro i k
  by_cases h : i = j
  · subst i
    simp only [Matrix.updateRow_self, Pi.zero_apply]
    exact hasDerivAt_const _ _
  · simp only [Matrix.updateRow_ne h]
    exact ha i k

/-- 伴随矩阵公式给出逆曲线的可微性。这里只需存在性，不预设逆矩阵微分公式。 -/
theorem MD.inv_exists (ha : MD A a s) (hn : (A s).det ≠ 0) :
    ∃ a', MD (fun r => (A r)⁻¹) a' s := by
  have hd (i j : Fin m) : DifferentiableAt ℝ (fun r => (A r)⁻¹ i j) s := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply]
    exact (ha.det_rows.fun_inv hn).differentiableAt.mul
      (ha.update j (Pi.single i 1)).det_rows.differentiableAt
  exact ⟨Matrix.of (fun i j => deriv (fun r => (A r)⁻¹ i j) s), fun i j => (hd i j).hasDerivAt⟩

theorem MD.local_equal (ha : MD A a s) (h : B =ᶠ[𝓝 s] A) : MD B a s := by
  intro i j
  exact (ha i j).congr_of_eventuallyEq (h.mono (fun _ hr => by simp only [hr]))

theorem MD.div_right (ha : MD A a s) (hb : MD B b s) (hn : (A s).det ≠ 0) :
    MD (fun r => B r * (A r)⁻¹) ((b - (B s * (A s)⁻¹) * a) * (A s)⁻¹) s := by
  obtain ⟨_, hi⟩ := ha.inv_exists hn
  have hR := hb.mul hi
  have he : (fun r => B r * (A r)⁻¹ * A r) =ᶠ[𝓝 s] B := by
    filter_upwards [ha.det_rows.continuousAt.eventually_ne hn] with r hr
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hr)
  have h := (hR.mul ha).unique (hb.local_equal he)
  have hc := eq_sub_of_add_eq h
  rw [← hc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), mul_one]
  exact hR

/-- 对称矩阵的平方迹是全部条目的平方和。 -/
theorem trace_square (M : Mat m) (hM : Mᵀ = M) :
    (M * M).trace = ∑ i, ∑ j, (M i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : M j i = M i j := congrArg (fun P : Mat m => P i j) hM
  rw [hij, sq]

theorem trace_square_nonneg (M : Mat m) (hM : Mᵀ = M) : 0 ≤ (M * M).trace := by
  rw [trace_square M hM]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_square_zero (M : Mat m) (hM : Mᵀ = M) (h : (M*M).trace = 0) : M = 0 := by
  rw [trace_square M hM] at h
  ext i j
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp h₁ j (Finset.mem_univ _))

end BoundaryArea.Radial
