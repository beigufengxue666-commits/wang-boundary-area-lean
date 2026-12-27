import BoundaryArea
import BoundaryArea.Density

/-!
# 正交标架中的第二基本形式
从 C ≥ I 推出 H ≥ m，迹取等迫使 C = I。把 Jacobi 比较接入散度的逐点估计。
-/
noncomputable section
open Matrix Set
namespace BoundaryArea
open Radial
variable {m : ℕ} {C : Mat m}

/-- C 是按外法向定义的第二基本形式的矩阵，已经归一化 k=1。 -/
structure ConvexForm (C : Mat m) : Prop where
  symm : Cᵀ = C
  lower : ∀ v : Fin m → ℝ, v ⬝ᵥ v ≤ v ⬝ᵥ (C *ᵥ v)

namespace ConvexForm
theorem positive (h : ConvexForm C) (v : Fin m → ℝ) :
    0 ≤ v ⬝ᵥ ((C - 1) *ᵥ v) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub]
  exact sub_nonneg.mpr (h.lower v)

theorem diag (h : ConvexForm C) (i : Fin m) : 0 ≤ (C - 1) i i := by
  have hv := h.positive (Pi.single i 1)
  rw [mulVec_single_one, single_dotProduct, one_mul] at hv
  exact hv

theorem mean (h : ConvexForm C) : (m : ℝ) ≤ C.trace := by
  have ht : 0 ≤ (C-1).trace := Finset.sum_nonneg fun i _ => h.diag i
  rw [trace_sub, trace_one, Fintype.card_fin] at ht
  exact sub_nonneg.mp ht

theorem rigid (h : ConvexForm C) (he : C.trace = m) : C = 1 := by
  have ht : (C-1).trace = 0 := by rw [trace_sub, trace_one, Fintype.card_fin, he, sub_self]
  have hd (i : Fin m) : (C-1) i i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.diag j)).mp ht i (Finset.mem_univ i)
  have hs : (C-1)ᵀ = C-1 := by rw [transpose_sub, h.symm, transpose_one]
  apply sub_eq_zero.mp
  ext i j
  have hu := h.positive (Pi.single i 1 + Pi.single j 1)
  have hv := h.positive (Pi.single i 1 - Pi.single j 1)
  simp only [mulVec_add, mulVec_sub, mulVec_single_one, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, single_dotProduct, one_mul, col_apply, hd] at hu hv
  have hji : (C-1) j i = (C-1) i j := congrArg (fun A : Mat m => A i j) hs
  change (C-1) i j = 0
  linarith only [hu, hv, hji]

end ConvexForm

/-- 正则点的原始公式。V 是切向梯度，N 是法向 Hessian，d 是加权场的散度。
    输入的是 Gauss 公式、距离梯度分解及乘积求导后的表达式，未输入比较不等式。 -/
def BoundaryJet (C : Mat m) (g : ℝ → ℝ) (t b d : ℝ) : Prop :=
  ∃ (F : Frame m (2*t)) (V : Fin m → ℝ) (N : ℝ), F.RicNonneg ∧
    V ⬝ᵥ V + b^2 = 1 ∧
    d = g t * ((1/b)*((F.shape (2*t)).trace - C.trace*b - N) -
      (1/b^2)*(-b*N + V ⬝ᵥ (C *ᵥ V))) + deriv g t / (2*b) * (V ⬝ᵥ V)

theorem BoundaryJet.loss {t b d : ℝ} {g : ℝ → ℝ}
    (j : BoundaryJet C g t b d) (c : ConvexForm C)
    (ht : 0 < t) (hb : 0 < b) (hg : 0 ≤ g t) :
    d + g t * (C.trace - m) ≤ D m (g t) (deriv g t) t b := by
  obtain ⟨F, V, N, hr, hn, hd⟩ := j
  have hV : V ⬝ᵥ V = 1-b^2 := by linarith only [hn]
  have hl := F.laplace_comparison hr (s := 2*t) ⟨by positivity, le_rfl⟩
  have hC : 1-b^2 ≤ V ⬝ᵥ (C *ᵥ V) := hV ▸ c.lower V
  rw [hd, cancel_normal hb, hV]
  exact divergence_bound m hg hb ht hl hC

end BoundaryArea
