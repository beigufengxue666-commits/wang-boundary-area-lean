import BoundaryArea.Germ
import Mathlib.Tactic.Linarith

/-! 欧氏坐标内的 Lipschitz 磨光和正则点的一阶收敛。 -/
noncomputable section
open Set Filter Function ContinuousLinearMap MeasureTheory Metric
open scoped Convolution Topology ContDiff NNReal
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem smooth_lip {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (j : ℕ) :
    LipschitzWith K (smooth μ f j) := by
  let φ := kernel (E:=E) j
  have h := (φ.hasCompactSupport_normed (μ:=μ)).convolutionExists_left (μ:=μ) (lsmul ℝ ℝ)
    (φ.continuous_normed (μ:=μ)) hf.continuous.locallyIntegrable
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,smooth,convolution,convolution,← integral_sub (h x) (h y)]
  have hb := (φ.integrable_normed (μ:=μ)).mul_const ((K:ℝ)*dist x y)
  refine (norm_integral_le_of_norm_le hb ?_).trans ?_
  · apply Eventually.of_forall
    intro a
    change ‖φ.normed μ a * f (x-a) - φ.normed μ a * f (y-a)‖ ≤
      φ.normed μ a * (K*dist x y)
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (φ.nonneg_normed _),← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
    simpa only [dist_sub_right] using hf.dist_le_mul (x-a) (y-a)
  · rw [integral_mul_const,φ.integral_normed,one_mul]

theorem smooth_lip_deriv {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (j : ℕ) (x : E) :
    ‖fderiv ℝ (smooth μ f j) x‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ (smooth_lip μ hf j)

theorem smooth_lip_value {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (j : ℕ) (x : E) :
    |smooth μ f j x| ≤ |f x| + K := by
  have h : dist (smooth μ f j x) (f x) ≤ K := by
    apply ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    have hr : (kernel (E:=E) j).rOut ≤ 1 := by
      change 1/((j:ℝ)+1) ≤ 1
      exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    exact (hf.dist_le_mul y x).trans (mul_le_of_le_one_right K.coe_nonneg
      ((mem_ball.mp hy).le.trans hr))
  have ht := dist_triangle (smooth μ f j x) (f x) 0
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_germ {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  let φ : ContDiffBump x := ⟨(r/2)/2,r/2,by positivity,half_lt_self (half_pos hr)⟩
  refine ⟨fun y => φ y * f y,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ tsupport φ
    · rw [φ.tsupport_eq] at h
      have h₁ : y ∈ ball x r := closedBall_subset_ball (half_lt_self hr) h
      have h₂ : ContDiffAt ℝ 1 f y := hs h₁
      exact φ.contDiffAt.mul h₂
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      rw [show φ z = 0 from hz,zero_mul]
  · exact φ.hasCompactSupport.mul_right
  · filter_upwards [φ.eventuallyEq_one] with z hz
    rw [show φ z = 1 from hz,one_mul]

theorem smooth_local_deriv {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    Tendsto (fun j => fderiv ℝ (smooth μ f j) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨g,hg,hc,he⟩ := compact_germ hf
  rw [he.fderiv_eq]
  apply (smooth_tendsto μ (hg.continuous_fderiv le_rfl) x).congr'
  filter_upwards [smooth_germ μ he] with j hj
  rw [← smooth_fderiv μ hg hc,hj.fderiv_eq]

end BoundaryArea.Weak
end
