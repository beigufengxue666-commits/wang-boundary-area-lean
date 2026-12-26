import BoundaryArea.Mean

/-! # 八维的零平均条件与谱项的梯度表达式 -/
noncomputable section
open MeasureTheory Set Filter Matrix
namespace BoundaryArea
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {t : S × S → ℝ} {T : ℝ}

theorem centered_zero (hA : 0 < μ.real univ) (ht : Measurable t)
    (hb : ∀ x, |t x| ≤ T) (p : S) :
    (∫ x, centered t (mean μ t) (p,x) ∂μ) = 0 := by
  have hm : Measurable (fun x => 1 - 2*t (p,x)^2) :=
    measurable_const.sub (measurable_const.mul
      ((ht.comp (measurable_const.prodMk measurable_id)).pow_const 2))
  have hi : Integrable (fun x => 1 - 2*t (p,x)^2) μ := by
    refine (integrable_const (1+2*T^2)).mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have hs : t (p,x)^2 ≤ T^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (p,x)) 2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hs],by linarith [sq_nonneg (t (p,x)),sq_nonneg T]⟩
  change (∫ x, (1 - 2*t (p,x)^2) - mean μ t p ∂μ) = 0
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul,mean,
    mul_div_cancel₀ _ hA.ne',sub_self]

/-- V = ∇Σr 且 |V|²+b²=1。此时 ∇Σ(1−2t²−c) = −2t V。 -/
theorem spectral_gradient (s b c : ℝ) (V : Vec 7) (hv : V ⬝ᵥ V + b^2 = 1) :
    X8 s b c = ((-2*s) • V) ⬝ᵥ ((-2*s) • V) - 7*(1-2*s^2-c)^2 := by
  have hn : V ⬝ᵥ V = 1-b^2 := by linarith only [hv]
  rw [smul_dotProduct,dotProduct_smul,hn]
  simp only [smul_eq_mul,X8]
  ring

end BoundaryArea
