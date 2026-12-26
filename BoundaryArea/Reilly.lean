import BoundaryArea.Shape

/-!
# 从 Reilly 恒等式推出谱修正项非负
使用 Δφ=h 的弱解与其调和延拓，直接配平方。不使用特征函数展开。
本模块证明从 Reilly 和 Green 两个积分恒等式到所需下界的步骤。
-/
noncomputable section
open MeasureTheory Matrix Filter
namespace BoundaryArea
open Radial

abbrev Vec (m : ℕ) := Fin m → ℝ

def reillyTerm {m : ℕ} (C : Mat m) (l h : ℝ) (W : Vec m) : ℝ :=
  C.trace * l^2 + 2*l*h + W ⬝ᵥ (C *ᵥ W)

set_option maxHeartbeats 500000 in
theorem reilly_square {m : ℕ} {C : Mat m} (hc : ConvexForm C)
    (l h : ℝ) (V W : Vec m) :
    0 ≤ V ⬝ᵥ V - m*h^2 + (m : ℝ)^2*reillyTerm C l h W +
      (2*m)*(V ⬝ᵥ W + h^2) := by
  have hpow : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hv : 0 ≤ V ⬝ᵥ V + (2*m)*(V ⬝ᵥ W) + (m : ℝ)^2*(W ⬝ᵥ W) := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    linarith only [sq_nonneg (V i + m*W i)]
  have hA := mul_nonneg (sq_nonneg (m : ℝ))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hc.mean) (sq_nonneg l))
      (sub_nonneg.mpr (hc.lower W)))
  unfold reillyTerm
  linarith only [hA, hv, mul_nonneg hpow (sq_nonneg (m*l+h))]

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {μ : Measure S} {ν : Measure M} {m : ℕ} {C : S → Mat m} {h X : S → ℝ}

/-- V=∇h，W=∇φ，l 为 φ 的调和延拓的法向导数。
    bulk 代表 |Hess u|²+Ric(∇u,∇u)。可在极点和终点的乘积空间上使用。 -/
structure ReillyData (ν : Measure M) (μ : Measure S) (C : S → Mat m)
    (h X : S → ℝ) where
  l : S → ℝ
  V : S → Vec m
  W : S → Vec m
  bulk : M → ℝ
  interior : 0 ≤ᵐ[ν] bulk
  grad : ∀ᵐ x ∂μ, X x = V x ⬝ᵥ V x - m*(h x)^2
  reilly_int : Integrable (fun x => reillyTerm (C x) (l x) (h x) (W x)) μ
  green_int : Integrable (fun x => V x ⬝ᵥ W x + (h x)^2) μ
  green : (∫ x, V x ⬝ᵥ W x + (h x)^2 ∂μ) = 0
  reilly : (∫ x, reillyTerm (C x) (l x) (h x) (W x) ∂μ) = -(∫ y, bulk y ∂ν)

namespace ReillyData
variable (r : ReillyData ν μ C h X)
theorem gap (hc : ∀ᵐ x ∂μ, ConvexForm (C x)) (hi : Integrable X μ) :
    (m : ℝ)^2 * (∫ y, r.bulk y ∂ν) ≤ ∫ x, X x ∂μ := by
  let R := fun x => reillyTerm (C x) (r.l x) (h x) (r.W x)
  let G := fun x => r.V x ⬝ᵥ r.W x + (h x)^2
  have hr : Integrable (fun x => (m : ℝ)^2*R x) μ := r.reilly_int.const_mul _
  have hg : Integrable (fun x => (2*m : ℝ)*G x) μ := r.green_int.const_mul _
  have h₁ : Integrable (fun x => X x + (m : ℝ)^2*R x) μ := hi.add hr
  have hn : 0 ≤ ∫ x, X x + (m : ℝ)^2*R x + (2*m : ℝ)*G x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hc, r.grad] with x cx hx
    simp only [Pi.zero_apply, hx]
    exact reilly_square cx _ _ _ _
  rw [integral_add h₁ hg, integral_add hi hr, integral_const_mul, integral_const_mul] at hn
  unfold R G at hn
  rw [r.reilly, r.green] at hn
  linarith only [hn]

include r in
theorem nonneg (hc : ∀ᵐ x ∂μ, ConvexForm (C x)) (hi : Integrable X μ) :
    0 ≤ ∫ x, X x ∂μ :=
  le_trans (mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae r.interior)) (r.gap hc hi)

end ReillyData
end BoundaryArea
