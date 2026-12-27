import BoundaryArea.Mollifier

/-! 卷积对局部相等的函数最终给出相同的函数芽。
正则区域只需在所考察的点附近有 C² 延拓，其余地方可含割迹。 -/
noncomputable section
open Set Filter Function ContinuousLinearMap MeasureTheory Metric
open scoped Convolution Topology ContDiff
namespace BoundaryArea.Weak

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → V} {x : E}

theorem smooth_germ (h : f =ᶠ[𝓝 x] g) :
    ∀ᶠ j in atTop, smooth μ f j =ᶠ[𝓝 x] smooth μ g j := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hr))] with j hj
  filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz
  unfold smooth MeasureTheory.convolution
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : (kernel j).normed μ y = 0
  · simp [hy]
  have hsup : y ∈ support ((kernel j).normed μ) := hy
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hsup
  have hyy : dist (z-y) z < r/2 := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hsup.trans hj
  have he' : f (z-y) = g (z-y) := he (mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ z _)
    ((add_lt_add hyy (mem_ball.mp hz)).trans_eq (add_halves _))))
  simp only [he']

variable [CompleteSpace V]

theorem smooth_at_regular (h : f =ᶠ[𝓝 x] g) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    Tendsto (fun j => fderiv ℝ (smooth μ f j) x) atTop (𝓝 (fderiv ℝ f x)) ∧
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (smooth μ f j)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) x)) := by
  have he := smooth_germ μ h
  have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  rw [hd.eq_of_nhds,hd.fderiv_eq]
  obtain ⟨h₁,h₂⟩ := smooth_two μ hg hc x
  exact ⟨h₁.congr' (he.mono fun _ h' => h'.symm.fderiv_eq),
    h₂.congr' (he.mono fun _ h' => (h'.symm.fderiv (𝕜:=ℝ)).fderiv_eq)⟩

end BoundaryArea.Weak
