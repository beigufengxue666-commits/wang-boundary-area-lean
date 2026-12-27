import BoundaryArea.Mollifier
import Mathlib.Tactic.Linarith

/-! 非负单位质量卷积保持二次上支撑给出的中点不等式。 -/
noncomputable section
open Set Filter Function ContinuousLinearMap MeasureTheory Metric
open scoped Convolution Topology
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} {K r : ℝ}

def Supported (f : E → ℝ) (K r : ℝ) (x : E) : Prop :=
  ∃ L : E →L[ℝ] ℝ, ∀ v : E, ‖v‖ < r →
    f (x+v) ≤ f x + L v + (K/2)*‖v‖^2

theorem Supported.midpoint (h : Supported f K r x) (v : E) (hv : ‖v‖ < r) :
    f (x+v) + f (x-v) ≤ 2*f x + K*‖v‖^2 := by
  obtain ⟨L,hL⟩ := h
  have h₁ := hL v hv
  have h₂ := hL (-v) (by rwa [norm_neg])
  rw [← sub_eq_add_neg,map_neg,norm_neg] at h₂
  linarith only [h₁,h₂]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem smooth_integrable (hf : Continuous f) (j : ℕ) (u : E) :
    Integrable (fun y => (kernel j).normed μ y * f (u-y)) μ :=
  ((kernel j).hasCompactSupport_normed (μ:=μ)).convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) ((kernel j).integrable_normed (μ:=μ)).locallyIntegrable hf u

theorem smooth_midpoint (hf : Continuous f) (j : ℕ)
    (h : ∀ z ∈ ball x (kernel (E:=E) j).rOut, Supported f K r z)
    (v : E) (hv : ‖v‖ < r) :
    smooth μ f j (x+v) + smooth μ f j (x-v) ≤ 2*smooth μ f j x + K*‖v‖^2 := by
  let k := (kernel j).normed μ
  have hk : Integrable k μ := (kernel j).integrable_normed
  have hi (z : E) : Integrable (fun y => k y * f (z-y)) μ := smooth_integrable μ hf j z
  have he : (∫ y, k y ∂μ) = 1 := (kernel j).integral_normed
  have hr : K*‖v‖^2 = ∫ y, k y * (K*‖v‖^2) ∂μ := by
    rw [integral_mul_const,he,one_mul]
  change (∫ y, k y * f (x+v-y) ∂μ) + (∫ y, k y * f (x-v-y) ∂μ) ≤
    2*(∫ y, k y * f (x-y) ∂μ) + K*‖v‖^2
  rw [hr,← integral_add (hi _) (hi _),← integral_const_mul,
    ← integral_add ((hi x).const_mul 2) (hk.mul_const _)]
  refine integral_mono ((hi _).add (hi _)) (((hi _).const_mul _).add (hk.mul_const _)) ?_
  intro y
  simp only
  by_cases hy : k y = 0
  · simp [hy]
  have hs : y ∈ support ((kernel j).normed μ) := hy
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hs
  have hm := (h (x-y) (by rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]; exact hs)).midpoint v hv
  rw [add_sub_right_comm x v y,sub_right_comm x v y,← mul_add]
  obtain hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ k y from (kernel j).nonneg_normed y)
  linarith only [hh]

end BoundaryArea.Weak
