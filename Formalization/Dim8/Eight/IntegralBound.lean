import Eight.Limit
import Eight.Neumann

/-! 分部积分与 Neumann 逼近的两步归约。体积测度与边界测度按相同常数缩放。 -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace BoundaryArea.Neumann
open Collar
variable {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    {μ : Measure M} {ν : Measure X}

structure Stokes (μ : Measure M) (ν : Measure X)
    (bulk : M → ℝ) (outward tangential : X → ℝ) : Prop where
  intBulk : Integrable bulk μ
  intNormal : Integrable outward ν
  intSide : Integrable tangential ν
  total : (∫ y, bulk y ∂μ) = ∫ x, outward x ∂ν
  closed : (∫ x, tangential x ∂ν) = 0

theorem stokes_estimate {bulk : M → ℝ} {outward tangential : X → ℝ}
    (hs : Stokes μ ν bulk outward tangential)
    {f e : X → ℝ} (hi : Integrable (Score ν f e) ν)
    (z : Sq μ)
    (hb : ∀ᵐ y ∂μ, bulk y ≤ (z y)^2)
    (hw : ∀ᵐ x ∂ν, 7*(f x - avg ν f)^2 - e x ≤ outward x - tangential x) :
    -(∫ x, Score ν f e x ∂ν) ≤ ∫ y, (z y)^2 ∂μ := by
  have h₁ : Integrable (fun y => (z y)^2) μ := (Lp.memLp z).integrable_sq
  calc
    _ = ∫ x, -Score ν f e x ∂ν := (integral_neg _).symm
    _ ≤ ∫ x, (outward x - tangential x) ∂ν := by
      apply integral_mono_ae hi.neg (hs.intNormal.sub hs.intSide)
      filter_upwards [hw] with x hx
      change -(e x - 7*(f x - avg ν f)^2) ≤ outward x - tangential x
      rw [neg_sub]
      exact hx
    _ = ∫ y, bulk y ∂μ := by
      rw [integral_sub hs.intNormal hs.intSide,hs.closed,sub_zero,hs.total]
    _ ≤ _ := integral_mono_ae hs.intBulk h₁ hb

/-- 右端的正交条件是对齐次 Neumann 拉普拉斯像的稠密性检验。 -/
def OnlyConstants (K : Submodule ℝ (Sq μ)) : Prop :=
  ∀ y : Sq μ, (∀ z ∈ K, (∫ x, y x*z x ∂μ) = 0) → ∃ c : ℝ, ∀ᵐ x ∂μ, y x = c

theorem tested [IsFiniteMeasure μ] (K : Submodule ℝ (Sq μ))
    (ha : OnlyConstants K) (v : Sq μ) (hv : (∫ y, v y ∂μ) = 0)
    {f e : X → ℝ} (hf : Integrable f ν) (hi : Integrable (Score ν f e) ν)
    (hreilly : ∀ z ∈ K, ∃ (bulk : M → ℝ) (outward tangential : X → ℝ),
      Stokes μ ν bulk outward tangential ∧
      (∀ᵐ y ∂μ, bulk y ≤ ((v-z) y)^2) ∧
      (∀ᵐ x ∂ν, 7*(f x - avg ν f)^2 - e x ≤ outward x - tangential x)) :
    Tested ν f e := by
  refine ⟨hf,hi,neg_nonpos.mp (scalar_bound K ha v hv ?_)⟩
  intro z hz
  obtain ⟨b,o,t,hs,hb,hw⟩ := hreilly z hz
  refine (stokes_estimate hs hi (v-z) hb hw).trans_eq (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub v z] with y hy
  rw [hy,Pi.sub_apply]

end BoundaryArea.Neumann
end
