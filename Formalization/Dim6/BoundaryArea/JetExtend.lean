import BoundaryArea.ParallelFrame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! 沿时间轴把局部 C¹ 函数延拓为全局 C¹ 函数，再两次积分以保留初值。
区间外只要求正则性，不声称几何方程仍然成立。 -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
namespace BoundaryArea.LC

theorem extend_one {W : ℝ → ℝ} (h : ContDiffAt ℝ 1 W 0) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧ w =ᶠ[𝓝 0] W := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp (h.eventually (by simp))
  let χ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := fun s => χ s * s
  have hp : ContDiff ℝ 1 φ := χ.contDiff.mul contDiff_id
  have hm (s : ℝ) : φ s ∈ ball (0:ℝ) r := by
    by_cases hh : dist s 0 < r
    · rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
      rw [dist_zero_right,Real.norm_eq_abs] at hh
      change |χ s * s| < r
      rw [abs_mul,abs_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) χ.le_one) hh
    · have hz : χ s = 0 := χ.zero_of_le_dist (le_of_not_gt hh)
      simpa only [φ,hz,zero_mul] using (mem_ball_self (x:=(0:ℝ)) hr)
  refine ⟨W ∘ φ,contDiff_iff_contDiffAt.mpr fun s => (hb _ (hm s)).comp s hp.contDiffAt,?_⟩
  filter_upwards [χ.eventuallyEq_one] with s hs
  change χ s = 1 at hs
  simp only [Function.comp_apply,φ,hs,one_mul]

theorem recover_primitive {u D : ℝ → ℝ} (hc : Continuous D)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (D t) t) :
    ∃ v : ℝ → ℝ, (∀ t, HasDerivAt v (D t) t) ∧ v =ᶠ[𝓝 0] u := by
  let v := fun t => u 0 + ∫ r in (0:ℝ)..t, D r
  have hd (t) : HasDerivAt v (D t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (u 0)
  refine ⟨v,hd,?_⟩
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => v s - u s) 0 t := by
    filter_upwards [he] with t ht
    simpa only [sub_self] using (hd t).fun_sub ht
  filter_upwards [const_germ hh] with s hs
  have h₀ : v 0 = u 0 := by simp [v]
  rw [h₀,sub_self] at hs
  exact sub_eq_zero.mp hs

theorem extend_three {J V W : ℝ → ℝ} (h : ContDiffAt ℝ 1 W 0)
    (hJ : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt J (V s) s)
    (hV : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt V (W s) s) :
    ∃ j v w z : ℝ → ℝ, (∀ t, HasDerivAt j (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧
      (∀ t, HasDerivAt w (z t) t) ∧ Continuous z ∧
      j =ᶠ[𝓝 0] J ∧ v =ᶠ[𝓝 0] V ∧ w =ᶠ[𝓝 0] W := by
  obtain ⟨w,hw,ew⟩ := extend_one h
  obtain ⟨v,hv,ev⟩ := recover_primitive (u:=V) hw.continuous
    ((hV.and ew).mono fun _ ht => ht.2.symm ▸ ht.1)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  obtain ⟨j,hj,ej⟩ := recover_primitive (u:=J) hc
    ((hJ.and ev).mono fun _ ht => ht.2.symm ▸ ht.1)
  exact ⟨j,v,w,deriv w,hj,hv,fun t => (hw.differentiable le_rfl t).hasDerivAt,
    hw.continuous_deriv le_rfl,ej,ev,ew⟩

end BoundaryArea.LC
