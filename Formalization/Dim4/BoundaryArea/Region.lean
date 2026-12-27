import BoundaryArea.Table
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # 从两个三角形上的半开方格回到闭单位正方形 -/
noncomputable section
open Set
namespace BoundaryArea.Cert

theorem cont_ev (p : Poly) : Continuous (fun x => ev x p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

theorem cont_val (p : Table) : Continuous (fun a : ℝ × ℝ => val a.1 a.2 p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact ((cont_ev c).comp continuous_snd).add (continuous_fst.mul ih)

theorem on_closed (p : Table)
    (h : ∀ {x y : ℝ}, x ∈ Ico 0 1 → y ∈ Ico 0 1 → 0 ≤ val x y p)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ val x y p := by
  have he : closure (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ⊆
      {a : ℝ × ℝ | 0 ≤ val a.1 a.2 p} :=
    closure_minimal (fun _ ha => h ha.1 ha.2) (isClosed_le continuous_const (cont_val p))
  rw [closure_prod_eq, closure_Ico zero_ne_one] at he
  exact he (show (x,y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨hx, hy⟩)

theorem triangle {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : y ≤ x) : ∃ v ∈ Icc (0 : ℝ) 1, y = x*v := by
  rcases hx.1.eq_or_lt with e | e
  · rw [← e] at h ⊢
    exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [zero_mul]; exact le_antisymm h hy.1⟩
  · exact ⟨y/x, ⟨div_nonneg hy.1 e.le, (div_le_one e).mpr h⟩,
      (mul_div_cancel₀ _ e.ne').symm⟩

end BoundaryArea.Cert
