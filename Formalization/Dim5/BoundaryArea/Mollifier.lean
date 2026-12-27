import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! 局部磨光。对连续函数用支撑在半径 1/(j+1) 内的正核卷积。
在有光滑延拓的点，取导与卷积可交换。 -/
noncomputable section
open Set Filter Function ContinuousLinearMap MeasureTheory Metric
open scoped Convolution Topology ContDiff
namespace BoundaryArea.Weak
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (μ : Measure E) [μ.IsAddHaarMeasure]

def kernel (j : ℕ) : ContDiffBump (0:E) where
  rIn := (1/((j:ℝ)+1))/2
  rOut := 1/((j:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def smooth (f : E → V) (j : ℕ) := (kernel j).normed μ ⋆[lsmul ℝ ℝ,μ] f

omit [CompleteSpace V] in
theorem smooth_order {f : E → V} (hf : Continuous f) (j : ℕ) (n : ℕ∞) :
    ContDiff ℝ n (smooth μ f j) :=
  ((kernel j).hasCompactSupport_normed (μ:=μ)).contDiff_convolution_left _
    ((kernel j).contDiff_normed (μ:=μ)) hf.locallyIntegrable

theorem smooth_tendsto {f : E → V} (hf : Continuous f) (x : E) :
    Tendsto (fun j => smooth μ f j x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (φ:=kernel)
    tendsto_one_div_add_atTop_nhds_zero_nat hf x

omit [CompleteSpace V] in
theorem smooth_fderiv {f : E → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : ℕ) :
    fderiv ℝ (smooth μ f j) = smooth μ (fderiv ℝ f) j := by
  funext x
  have hh := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((kernel j).integrable_normed (μ:=μ)).locallyIntegrable hf x
  exact hh.fderiv

theorem smooth_two {f : E → V} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) :
    Tendsto (fun j => fderiv ℝ (smooth μ f j) x) atTop (𝓝 (fderiv ℝ f x)) ∧
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (smooth μ f j)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) x)) := by
  have h₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  simp only [smooth_fderiv μ h₁ hc,smooth_fderiv μ h₂ (hc.fderiv (𝕜:=ℝ))]
  exact ⟨smooth_tendsto μ h₂.continuous x,
    smooth_tendsto μ (h₂.continuous_fderiv le_rfl) x⟩

end BoundaryArea.Weak
