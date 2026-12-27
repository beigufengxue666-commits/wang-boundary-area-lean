import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! 半空间分部积分，第一坐标向内。仅要求开半空间可微，边界上连续。 -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace BoundaryArea.Neumann
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integral_partial_zero {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf le_rfl
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ:=μ)
    (LipschitzWith.const (1:ℝ)) hC hc (-v)
  simp_rw [(hf.differentiable le_rfl).differentiableAt.lineDeriv_eq_fderiv] at h
  simpa [lineDeriv] using h.symm

abbrev upHalf (μ : Measure E) := (volume.restrict (Ioi (0:ℝ))).prod μ

theorem tangential_term {f : ℝ → E → ℝ} (v : E)
    (hf : ∀ t > 0, ContDiff ℝ 1 (f t))
    (hc : ∀ t > 0, HasCompactSupport (f t))
    (hi : Integrable (fun z : ℝ × E => fderiv ℝ (f z.1) z.2 v) (upHalf μ)) :
    (∫ z : ℝ × E, fderiv ℝ (f z.1) z.2 v ∂upHalf μ) = 0 := by
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact integral_partial_zero (hf t ht) (hc t ht) v

omit [BorelSpace E] in
theorem normal_term {f df : ℝ × E → ℝ}
    (hf : ∀ y, ContinuousWithinAt (fun t => f (t,y)) (Ici 0) 0)
    (hd : ∀ y t, 0 < t → HasDerivAt (fun u => f (u,y)) (df (t,y)) t)
    (hlim : ∀ y, Tendsto (fun t => f (t,y)) atTop (𝓝 0))
    (hi : Integrable df (upHalf μ)) :
    (∫ z, df z ∂upHalf μ) = ∫ y, -f (0,y) ∂μ := by
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  exact (integral_Ioi_of_hasDerivAt_of_tendsto (hf y)
    (fun t ht => hd y t ht) hy (hlim y)).trans (zero_sub _)

theorem half_divergence {ι : Type*} [Fintype ι]
    {f df : ℝ × E → ℝ} {g : ι → ℝ → E → ℝ} (b : ι → E)
    (hf : ∀ y, ContinuousWithinAt (fun t => f (t,y)) (Ici 0) 0)
    (hd : ∀ y t, 0 < t → HasDerivAt (fun u => f (u,y)) (df (t,y)) t)
    (hlim : ∀ y, Tendsto (fun t => f (t,y)) atTop (𝓝 0))
    (hi : Integrable df (upHalf μ))
    (hg : ∀ i t, 0 < t → ContDiff ℝ 1 (g i t))
    (hc : ∀ i t, 0 < t → HasCompactSupport (g i t))
    (hj : ∀ i, Integrable (fun z : ℝ × E => fderiv ℝ (g i z.1) z.2 (b i)) (upHalf μ)) :
    (∫ z : ℝ × E, df z + ∑ i, fderiv ℝ (g i z.1) z.2 (b i) ∂upHalf μ) =
      ∫ y, -f (0,y) ∂μ := by
  rw [integral_add hi (integrable_finset_sum _ fun i _ => hj i),normal_term hf hd hlim hi,
    integral_finset_sum _ (fun i _ => hj i)]
  simp only [fun i => tangential_term (b i) (hg i) (hc i) (hj i),
    Finset.sum_const_zero,add_zero]

end BoundaryArea.Neumann
end
