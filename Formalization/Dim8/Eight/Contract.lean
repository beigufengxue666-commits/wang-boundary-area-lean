import BoundaryArea.CurvatureForm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! 对偶标架收缩。用重构公式同时处理坐标基及度量正交基。 -/
noncomputable section
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Frame (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : ι → E
  a : ι → E →L[ℝ] ℝ
  expand : ∀ v : E, ∑ i, (a i v) • e i = v

namespace Frame
variable (p : Frame ι E)

def tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (p.a i).comp (ContinuousLinearMap.apply ℝ E (p.e i))

theorem value (L : E →L[ℝ] E) : p.tr L = ∑ i, p.a i (L (p.e i)) := by
  simp only [tr,ContinuousLinearMap.sum_apply,comp_apply,apply_apply]

theorem rank_one (f : E →L[ℝ] ℝ) (v : E) :
    p.tr (f.smulRight v) = f v := by
  rw [value]
  calc
    _ = f (∑ i, p.a i v • p.e i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [smulRight_apply,map_smul,smul_eq_mul,mul_comm]
    _ = f v := by rw [p.expand]

theorem cyclic (q : Frame κ E) (P Q : E →L[ℝ] E) :
    p.tr (P.comp Q) = q.tr (Q.comp P) := by
  rw [value,value]
  calc
    _ = ∑ i, ∑ j, q.a j (Q (p.e i)) * p.a i (P (q.e j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [comp_apply]
      conv_lhs => rw [← q.expand (Q (p.e i))]
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [comp_apply]
      conv_rhs => rw [← p.expand (P (q.e j))]
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem invariant (q : Frame κ E) (S : E →L[ℝ] E) : p.tr S = q.tr S := by
  simpa using p.cyclic q S (ContinuousLinearMap.id ℝ E)

theorem square_nonneg (G : Form E) (hG : Positive G)
    (hp : ∀ i u, p.a i u = G (p.e i) u)
    (S : E →L[ℝ] E) (hs : ∀ u v, G u (S v) = G (S u) v) :
    0 ≤ p.tr (S.comp S) := by
  rw [value]
  apply Finset.sum_nonneg
  intro i _
  rw [hp,comp_apply,hs]
  by_cases h : S (p.e i) = 0
  · simp [h]
  exact (hG.pos _ h).le

end Frame
end BoundaryArea.Neumann
end
