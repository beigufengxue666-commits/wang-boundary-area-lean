import BoundaryArea.Velocity
import BoundaryArea.Index
import BoundaryArea.NullIndex

/-! # 最短弦内部无共轭点的指标型证明
X 在 [0,s] 上定义并在 s 处截成零场，Y 在 [0,L] 上定义。所需的变分公式仅涉及
这两个场的线性组合。把 Y 选为 t(L−t)w 可任意测试在 s 的导数跳跃。 -/
noncomputable section
open Set Matrix
namespace BoundaryArea.Radial
variable {m : ℕ} {s L : ℝ}

def bumpField (L : ℝ) (w : Coeff m) : Field m where
  y := fun t => (t*(L-t)) • w
  dy := fun t => (L-2*t) • w
  diff := by
    intro t
    have h := (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub L)
    convert h.smul_const w using 2
    ring
  cont := by fun_prop

namespace Variation
variable (v : Variation m L)

def SecondVariation : Prop :=
  ∀ s ∈ Ioo 0 L, ∀ X Y : Field m, X.y 0 = 0 → X.y s = 0 → Y.y 0 = 0 → Y.y L = 0 →
    ∀ q : ℝ, SecondAtMinimum
      (v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y)

theorem no_conjugate (hv : v.SecondVariation) (hs : s ∈ Ioo 0 L) : (v.J s).det ≠ 0 := by
  intro he
  obtain ⟨u,hu,hj⟩ := exists_mulVec_eq_zero_iff.mpr he
  let w := v.V s *ᵥ u
  let Y := bumpField L w
  have hx : (v.field u).y 0 = 0 := by simp [field,v.zero]
  have hy : Y.y 0 = 0 := by simp [Y,bumpField]
  have hy' : Y.y L = 0 := by simp [Y,bumpField]
  have h₁ := v.parts (Ioo_subset_Icc_self hs) u (v.field u) hx
  have h₂ := v.parts (Ioo_subset_Icc_self hs) u Y hy
  have hj' : (v.field u).y s = 0 := hj
  rw [hj',dotProduct_zero] at h₁
  have h₃ := index_kernel (hv s hs (v.field u) Y hx hj' hy hy') h₁
  rw [h₂] at h₃
  change w ⬝ᵥ ((s*(L-s)) • w) = 0 at h₃
  rw [dotProduct_smul,smul_eq_mul] at h₃
  have hp := mul_pos hs.1 (sub_pos.mpr hs.2)
  have heq : ∑ i, w i * w i = 0 := (mul_eq_zero.mp h₃).resolve_left hp.ne'
  apply v.velocity_nonzero (Ioo_subset_Ioc_self hs) hu hj
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j))).mp
    heq i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hh

theorem regular (hv : v.SecondVariation) (he : (v.J L).det ≠ 0) :
    ∀ s ∈ Ioc 0 L, (v.J s).det ≠ 0 := by
  intro s hs
  rcases hs.2.eq_or_lt with h|h
  · exact h.symm ▸ he
  exact v.no_conjugate hv ⟨hs.1,h⟩

theorem regular_exit {t b : ℝ} (f : Variation m (2*t)) {D : Mat m}
    (ht : 0 < t) (hb : 0 < b) (hb' : b ≤ 1)
    (hv : f.SecondVariation) (hr : ∀ s ∈ Ioo 0 (2*t), 0 ≤ (f.K s).trace)
    (he : ExitBlocks b (f.J (2*t)) D) (hd : D.det ≠ 0) :
    RegularExit m t b (f.J (2*t)).det D := by
  have h := f.regular hv (he.regular hb hd)
  refine ⟨ht,hb,hb',f.frame h,hr,?_,?_⟩
  · rw [f.original_jac]
  · rwa [f.original_jac]

end Variation
end BoundaryArea.Radial
