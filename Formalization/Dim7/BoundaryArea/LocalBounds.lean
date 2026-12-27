import BoundaryArea.Gradient
import BoundaryArea.Germ
import BoundaryArea.UniformSupport

/-! 在小球内同时控制正核卷积的梯度和 Hessian。 -/
noncomputable section
open Set Metric Filter MeasureTheory Topology
open scoped ContDiff
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {x : E} {R K A : ℝ}

theorem local_bounds (hf : Continuous f) (h : SupportsOn f x R K A) (hr : 0 < R)
    (hk : 0 ≤ K) (ha : A < 1) :
    ∃ ε > 0, ∃ B < 1, ∀ᶠ j in atTop, ContDiff ℝ ∞ (smooth μ f j) ∧
      ∀ y ∈ ball x ε, ∀ v : E,
        |fderiv ℝ (smooth μ f j) y v| ≤ B*‖v‖ ∧
        fderiv ℝ (fderiv ℝ (smooth μ f j)) y v v ≤ K*‖v‖^2 := by
  obtain ⟨r,hpos,hs,hb⟩ := smaller_radius hr ha K
  refine ⟨r/2,half_pos hpos,A+K*r/2,hb,?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hpos))] with j hj
  refine ⟨smooth_order μ hf j ⊤,?_⟩
  intro y hy v
  have he : (kernel (E:=E) j).rOut < r/2 := hj
  have hi : ball y (kernel (E:=E) j).rOut ⊆ ball x r := by
    intro z hz
    apply mem_ball.mpr
    linarith only [dist_triangle z y x,mem_ball.mp hz,mem_ball.mp hy,he]
  constructor
  · exact smooth_gradient μ hf hpos (fun _ hz _ hv => h.increment hk hpos hs (hi hz) hv) v
  · apply second_bound (smooth_order μ hf j 2) y v
    have ht : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
    filter_upwards [ht.eventually (gt_mem_nhds (show ‖(0:ℝ) • v‖ < R by simpa))] with t ht
    apply smooth_midpoint μ hf j _ (t • v) ht
    intro z hz
    obtain ⟨L,_,hd⟩ := h z (ball_subset_ball (by linarith : r ≤ R) (hi hz))
    exact ⟨L,hd⟩

end BoundaryArea.Weak
