import BoundaryArea.Matrices
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel

/-!
# 归一化 Jacobi 矩阵推出 Riccati 和 Wronskian 恒等式

设普通角 Jacobi 矩阵是 sA(s)，B=A'。对 (sA)''+K(sA)=0 展开，
得 B'=-(2/s)B-KA。K 是在平行标架中写出的径向曲率矩阵。
这个文件不假定 Riccati 方程、对称形算子或任何面积比较结论。
-/

noncomputable section
open Matrix Set Filter Topology
namespace BoundaryArea.Radial

lemma anti_segment {L : ℝ} {f : ℝ → ℝ}
    (hc : ∀ s ∈ Icc 0 L, ContinuousAt f s)
    (hd : ∀ s ∈ Ioo 0 L, ∃ d, HasDerivAt f d s ∧ d ≤ 0) :
    AntitoneOn f (Icc 0 L) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (hc s hs).continuousWithinAt)
  · rw [interior_Icc]
    intro s hs
    obtain ⟨_, h, _⟩ := hd s hs
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d, h, hle⟩ := hd s hs
    rw [h.deriv]
    exact hle

lemma const_segment {L : ℝ} {f : ℝ → ℝ}
    (hc : ∀ s ∈ Icc 0 L, ContinuousAt f s)
    (hd : ∀ s ∈ Ioo 0 L, HasDerivAt f 0 s)
    {s : ℝ} (hs : s ∈ Icc 0 L) : f s = f 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hs.1.trans hs.2⟩
  have hn := anti_segment hc (fun r hr => ⟨0, hd r hr, le_rfl⟩)
  have hp := anti_segment (f := fun r => - f r) (L := L)
    (fun r hr => (hc r hr).neg) (fun r hr => ⟨-0, (hd r hr).neg, by simp⟩)
  exact le_antisymm (hn h0 hs hs.1) (neg_le_neg_iff.mp (hp h0 hs hs.1))

/-- 解析输入。几何应用仍须为正则最短弦构造这组矩阵。 -/
structure Frame (m : ℕ) (L : ℝ) where
  A : ℝ → Mat m
  B : ℝ → Mat m
  K : ℝ → Mat m
  init : A 0 = 1
  regular : ∀ s ∈ Icc 0 L, (A s).det ≠ 0
  first : ∀ s ∈ Icc 0 L, MD A (B s) s
  secondZero : ∃ c, MD B c 0
  second : ∀ s ∈ Ioc 0 L, MD B ((-(2/s)) • B s - K s * A s) s
  curvatureSymm : ∀ s ∈ Ioc 0 L, (K s)ᵀ = K s

namespace Frame
variable {m : ℕ} {L s : ℝ} (F : Frame m L)

/-- S = I/s + R，其中 S 是未归一化的径向形算子。 -/
def R (s : ℝ) : Mat m := F.B s * (F.A s)⁻¹

def wr (s : ℝ) : Mat m := (F.A s)ᵀ * F.B s - (F.B s)ᵀ * F.A s

lemma second_exists (hs : s ∈ Icc 0 L) : ∃ c, MD F.B c s := by
  rcases hs.1.eq_or_lt with h | h
  · subst s
    exact F.secondZero
  · exact ⟨_, F.second s ⟨h, hs.2⟩⟩

lemma r_mul (hs : s ∈ Icc 0 L) : F.R s * F.A s = F.B s :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (F.regular s hs))

lemma r_diff (hs : s ∈ Icc 0 L) : ∃ c, MD F.R c s := by
  obtain ⟨c, hc⟩ := F.second_exists hs
  exact ⟨_, (F.first s hs).div_right hc (F.regular s hs)⟩

theorem riccati (hs : s ∈ Ioc 0 L) :
    MD F.R ((-(2/s)) • F.R s - F.K s - F.R s * F.R s) s := by
  have hs' := Ioc_subset_Icc_self hs
  have h := (F.first s hs').div_right (F.second s hs) (F.regular s hs')
  unfold R
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.regular s hs')), mul_one,
      Matrix.mul_assoc] at h
  exact h

private lemma wr_deriv (hs : s ∈ Ioc 0 L) :
    MD F.wr ((-(2/s)) • F.wr s) s := by
  have ha := F.first s (Ioc_subset_Icc_self hs)
  have hb := F.second s hs
  have hd := (ha.transpose.mul hb).sub (hb.transpose.mul ha)
  have he : (F.B s)ᵀ * F.B s + (F.A s)ᵀ * ((-(2/s)) • F.B s - F.K s * F.A s) -
      (((-(2/s)) • F.B s - F.K s * F.A s)ᵀ * F.A s + (F.B s)ᵀ * F.B s) =
      (-(2/s)) • F.wr s := by
    unfold wr
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, F.curvatureSymm s hs,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub]
    abel
  rw [← he]
  exact hd

theorem wronskian (hs : s ∈ Ioc 0 L) : F.wr s = 0 := by
  ext i j
  let f : ℝ → ℝ := fun r => r^2 * F.wr r i j
  have hc (r : ℝ) (hr : r ∈ Icc 0 L) : ContinuousAt f r := by
    obtain ⟨c, hb⟩ := F.second_exists hr
    have ha := F.first r hr
    have hd := (ha.transpose.mul hb).sub (hb.transpose.mul ha)
    exact (continuousAt_id.pow 2).mul (hd i j).continuousAt
  have hd (r : ℝ) (hr : r ∈ Ioo 0 L) : HasDerivAt f 0 r := by
    have h := ((hasDerivAt_id' r).fun_pow 2).fun_mul
      (F.wr_deriv (Ioo_subset_Ioc_self hr) i j)
    refine h.congr_deriv ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hne := hr.1.ne'
    norm_num
    field_simp
    ring
  have h := const_segment hc hd (Ioc_subset_Icc_self hs)
  have hne := (pow_pos hs.1 2).ne'
  simpa [f, hne] using h

theorem symmetric (hs : s ∈ Ioc 0 L) : (F.R s)ᵀ = F.R s := by
  have hh : (F.A s)ᵀ * F.B s = (F.B s)ᵀ * F.A s := sub_eq_zero.mp (F.wronskian hs)
  have hinv := Matrix.mul_nonsing_inv (F.A s)
    (isUnit_iff_ne_zero.mpr (F.regular s (Ioc_subset_Icc_self hs)))
  have ht : ((F.A s)⁻¹)ᵀ * (F.A s)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  unfold R
  rw [Matrix.transpose_mul]
  have h := congrArg (fun P : Mat m => ((F.A s)⁻¹)ᵀ * P * (F.A s)⁻¹) hh
  dsimp only at h
  rw [← Matrix.mul_assoc, ht, one_mul, Matrix.mul_assoc _ _ (F.A s)⁻¹,
      Matrix.mul_assoc (F.B s)ᵀ, hinv, mul_one] at h
  exact h.symm

end Frame
end BoundaryArea.Radial
