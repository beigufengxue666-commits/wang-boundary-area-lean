import BoundaryArea.IdS0
import BoundaryArea.IdS1
import BoundaryArea.IdL0
import BoundaryArea.IdL1
import BoundaryArea.Reduce8
import BoundaryArea.Region

/-!
# 八维单端和双点不等式
在短弦端按 t 和 z 的相对大小分三角形。
长弦端在 1-1/t、1-z 变量上作同样分解，包含极限边界。
-/
noncomputable section
open Set
namespace BoundaryArea.Eight
open Cert

theorem ps_nonneg {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ Ps t z := by
  rcases le_total z t with h|h
  · obtain ⟨v, hv, rfl⟩ := triangle ht hz h
    rw [identityS0]
    exact mul_nonneg (sq_nonneg _) (on_closed polyS0 positiveS0 ht hv)
  · obtain ⟨v, hv, rfl⟩ := triangle hz ht h
    rw [identityS1]
    exact mul_nonneg (sq_nonneg _) (on_closed polyS1 positiveS1 hz hv)

theorem pl_nonneg {r z : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ Pl r z := by
  have hu : 1-r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  have hw : 1-z ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  rcases le_total (1-z) (1-r) with h|h
  · obtain ⟨v,hv,he⟩ := triangle hu hw h
    have hh := on_closed polyL0 positiveL0 hu hv
    rw [← identityL0, ← he, sub_sub_cancel, sub_sub_cancel] at hh
    exact hh
  · obtain ⟨v,hv,he⟩ := triangle hw hu h
    have hh := on_closed polyL1 positiveL1 hw hv
    rw [← identityL1, ← he, sub_sub_cancel, sub_sub_cancel] at hh
    exact hh

theorem endpoint {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1) :
    F8 t z (ψ t) (ψ' t) 0 + 31/2*t^5*(t-z)^2/z^2*R8 t z +
      12/28*(t-z)^2 + pay t z ≤ z*w z := by
  have hp : 0 < 56*z^2*Ys t z := mul_pos (by positivity) (ys_pos ht hz)
  have h : 0 ≤ 56*z^2*Ys t z*remainder t z := by
    rcases le_or_gt t 1 with h|h
    · rw [← ps_id ht hz h]
      exact ps_nonneg ⟨ht.le,h⟩ ⟨hz.le,hz1⟩
    · rw [← pl_id ht hz h]
      exact mul_nonneg (pow_pos ht _).le
        (pl_nonneg ⟨by positivity, (div_le_one ht).mpr h.le⟩ ⟨hz.le,hz1⟩)
  have hh := nonneg_of_mul_nonneg_right h hp
  unfold remainder at hh
  linarith only [hh]

/-- 两个均值可以不同，且不需要关于它们的先验上界。 -/
theorem pair {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (c₁ c₂ : ℝ) :
    E 7 (g c₁) t a + t^7*((31/625)*X8 t a c₁) +
    (E 7 (g c₂) t b + t^7*((31/625)*X8 t b c₂)) +
    12/8750*((t-a)^2+(t-b)^2) ≤ b*weight a + a*weight b := by
  rw [scaled ht, scaled ht]
  apply pair8 ht ha hb (endpoint ht ha ha1) (endpoint ht hb hb1)
  unfold pay
  split
  · exact exchange8 _ _ _ _ _ _
  · exact exchange8_long ha1 hb1 (w_bounds ha ha1).2 (w_bounds hb hb1).2

end BoundaryArea.Eight
