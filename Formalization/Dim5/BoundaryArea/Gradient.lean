import BoundaryArea.Midpoint
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! 距离的局部 Lipschitz 常数经正核卷积不增。
只要求在卷积访问到的区域中有统一控制。 -/
noncomputable section
open Set Filter Function ContinuousLinearMap MeasureTheory Metric
open scoped Convolution Topology
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {x : E} {j : ℕ} {A r : ℝ}

theorem smooth_increment (hf : Continuous f) (v : E)
    (h : ∀ z ∈ ball x (kernel (E:=E) j).rOut, |f (z+v) - f z| ≤ A) :
    |smooth μ f j (x+v) - smooth μ f j x| ≤ A := by
  let k := (kernel j).normed μ
  have hk : Integrable k μ := (kernel j).integrable_normed
  have hi (z : E) : Integrable (fun y => k y * f (z-y)) μ := smooth_integrable μ hf j z
  have he : (∫ y, k y ∂μ) = 1 := (kernel j).integral_normed
  change |(∫ y, k y * f (x+v-y) ∂μ) - (∫ y, k y * f (x-y) ∂μ)| ≤ A
  rw [← integral_sub (hi _) (hi _)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, k y * A ∂μ := by
      refine integral_mono ((hi _).sub (hi _)).abs (hk.mul_const _) ?_
      intro y
      change |k y * f (x+v-y) - k y * f (x-y)| ≤ k y * A
      by_cases hy : k y = 0
      · simp [hy]
      have hs : y ∈ support ((kernel j).normed μ) := hy
      rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hs
      have hm := h (x-y) (by
        rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
        exact hs)
      have hn : 0 ≤ k y := (kernel j).nonneg_normed y
      rw [add_sub_right_comm x v y,← mul_sub,abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left hm hn
    _ = _ := by rw [integral_mul_const,he,one_mul]

theorem smooth_gradient (hf : Continuous f) (hr : 0 < r)
    (h : ∀ z ∈ ball x (kernel (E:=E) j).rOut, ∀ v : E, ‖v‖ < r →
      |f (z+v) - f z| ≤ A * ‖v‖) (v : E) :
    |fderiv ℝ (smooth μ f j) x v| ≤ A * ‖v‖ := by
  have hz : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := (smooth_order μ hf j 1).differentiable le_rfl
  have hd := (h₁ (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hz
  simp only [zero_smul,add_zero] at hd
  apply le_of_tendsto hd.tendsto_slope_zero_right.abs
  have ht : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
  have he := ht.eventually (gt_mem_nhds (show ‖(0:ℝ) • v‖ < r by simpa))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hh ht
  change 0 < t at ht
  have hb := smooth_increment μ hf (j:=j) (x:=x) (A:=A*‖t • v‖) (t • v)
    (fun z hz => h _ hz _ hh)
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,abs_mul,abs_inv,abs_of_pos ht]
  rw [inv_mul_le_iff₀ ht]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hb
  exact hb.trans_eq (by ring)

end BoundaryArea.Weak
