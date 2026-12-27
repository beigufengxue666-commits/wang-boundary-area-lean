import BoundaryArea.EightArea

/-! # 八维均值与谱项可积性。只需半弦长有界。 -/
noncomputable section
open MeasureTheory Filter Set
namespace BoundaryArea

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ]
    {t b : S × S → ℝ} {T : ℝ}

def mean (μ : Measure S) (t : S × S → ℝ) (p : S) :=
  (∫ x, 1 - 2*t (p,x)^2 ∂μ) / μ.real univ

lemma mean_measurable (μ : Measure S) [IsFiniteMeasure μ] (ht : Measurable t) :
    Measurable (mean μ t) := by
  have hm : Measurable (fun u => 1 - 2*t u^2) :=
    measurable_const.sub (measurable_const.mul (ht.pow_const 2))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div measurable_const

lemma mean_bound (hA : 0 < μ.real univ) (hb : ∀ x, |t x| ≤ T) (p : S) :
    |mean μ t p| ≤ 1 + 2*T^2 := by
  have h : ∀ᵐ x ∂μ, ‖1 - 2*t (p,x)^2‖ ≤ 1 + 2*T^2 := by
    refine Eventually.of_forall fun x => ?_
    have hs : t (p,x)^2 ≤ T^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (p,x)) 2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hs],by linarith [sq_nonneg (t (p,x)),sq_nonneg T]⟩
  unfold mean
  rw [abs_div,abs_of_pos hA,div_le_iff₀ hA,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const h

theorem spectral_integrable (r : Rays (μ.prod σ) (μ.prod μ) 7 t b)
    (hA : 0 < μ.real univ) (ht : ∀ x, |t x| ≤ T) :
    Integrable (spectral t b (mean μ t)) (μ.prod μ) := by
  let L := 1+2*T^2
  have hm : Measurable (spectral t b (mean μ t)) := by
    have hm' : Measurable fun x : S × S => mean μ t x.1 := (mean_measurable μ r.mt).comp measurable_fst
    have mt := r.mt
    have mb := r.mb
    unfold spectral X8
    fun_prop
  refine (integrable_const (4*T^2+7*(2*L)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [r.regular] with x hx
  have hs : t x ^ 2 ≤ T^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht x) 2
  have hb : 0 ≤ 1-b x^2 := sub_nonneg.mpr (pow_le_one₀ hx.2.1.le hx.2.2)
  have hv : 4*t x^2*(1-b x^2) ≤ 4*T^2 := by
    linarith only [hs,mul_nonneg (sq_nonneg (t x)) (sq_nonneg (b x))]
  have hl : |1-2*t x^2-mean μ t x.1| ≤ 2*L := by
    have hc := abs_le.mp (mean_bound hA ht x.1)
    unfold L
    exact abs_le.mpr ⟨by linarith [hc.2],by linarith [hc.1,sq_nonneg (t x),sq_nonneg T]⟩
  have hl' : (1-2*t x^2-mean μ t x.1)^2 ≤ (2*L)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [Real.norm_eq_abs]
  unfold spectral X8
  exact abs_le.mpr ⟨by linarith only [hl',sq_nonneg T,mul_nonneg (sq_nonneg (t x)) hb],
    by linarith only [hv,sq_nonneg (2*L),sq_nonneg (1-2*t x^2-mean μ t x.1)]⟩

end BoundaryArea
