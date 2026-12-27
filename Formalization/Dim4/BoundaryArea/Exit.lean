import BoundaryArea.Angular

/-!
# 端点面积因子
同一个微分在两套正交标架中的分块表示，第一列是径向单位切向量。
先按平行标架展开，再按终点法向和边界切向量展开。
-/
noncomputable section
open Matrix Set MeasureTheory
namespace BoundaryArea
open Radial
variable {m : ℕ}

abbrev Ambient (m : ℕ) := Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ

def ExitBlocks (b : ℝ) (J D : Mat m) : Prop :=
  ∃ (P Q : Ambient m) (r : Matrix (Fin 1) (Fin m) ℝ) (v : Matrix (Fin m) (Fin 1) ℝ),
    Pᵀ * P = 1 ∧ Qᵀ * Q = 1 ∧
      P * fromBlocks (1 : Mat 1) r 0 J =
      Q * fromBlocks (fun _ _ => b : Mat 1) 0 v D

lemma orth_det {A : Ambient m} (h : Aᵀ * A = 1) : |A.det| = 1 := by
  have hd := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one] at hd
  nlinarith [sq_abs A.det,abs_nonneg A.det]

theorem ExitBlocks.det {b : ℝ} {J D : Mat m} (h : ExitBlocks b J D)
    (hb : 0 < b) (hj : 0 ≤ J.det) : |D.det| = J.det / b := by
  obtain ⟨P,Q,r,v,hP,hQ,he⟩ := h
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,
    one_mul,det_fin_one] at hd
  have he' := congrArg abs hd
  simp only [abs_mul,orth_det hP,orth_det hQ,one_mul,abs_of_nonneg hj,abs_of_pos hb] at he'
  exact (eq_div_iff hb.ne').mpr (by rw [mul_comm]; exact he'.symm)

/-- Ω 外的方向可以被舍弃；在 Ω 内，D 是终点映射相对于正交标架的微分。 -/
def RegularExit (m : ℕ) (t b j : ℝ) (D : Mat m) : Prop :=
  0 < t ∧ 0 < b ∧ b ≤ 1 ∧
  ∃ F : Frame m (2*t), F.RicNonneg ∧ j = (F.jac (2*t)).det ∧
    ExitBlocks b (F.jac (2*t)) D

theorem RegularExit.det {t b j : ℝ} {D : Mat m}
    (e : RegularExit m t b j D) : |D.det| = j / b := by
  obtain ⟨ht,hb,_,F,_,rfl,h⟩ := e
  have hl : 0 < 2*t := by positivity
  apply h.det hb
  rw [F.jac_det]
  exact (mul_pos (pow_pos hl _) (F.density_pos ⟨hl.le,le_rfl⟩)).le

end BoundaryArea
