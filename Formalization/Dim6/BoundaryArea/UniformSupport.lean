import BoundaryArea.SecondDifference
import BoundaryArea.Midpoint

/-! 由单侧二次支撑和支撑斜率上界，得到小球内严格小于一的斜率界，
并对正核卷积给出全方向 Hessian 上界。 -/
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
    {x : E} {K A R : ℝ}

def SupportsOn (f : E → ℝ) (x : E) (R K A : ℝ) : Prop :=
  ∀ z ∈ ball x R, ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ A ∧
    ∀ v : E, ‖v‖ < R → f (z+v) ≤ f z + L v + (K/2)*‖v‖^2

theorem SupportsOn.increment (h : SupportsOn f x R K A) (hk : 0 ≤ K)
    {r : ℝ} (hr : 0 < r) (hs : 2*r ≤ R) {z : E} (hz : z ∈ ball x r)
    {v : E} (hv : ‖v‖ < r) :
    |f (z+v)-f z| ≤ (A+K*r/2)*‖v‖ := by
  have hz' : z+v ∈ ball x R := by
    rw [mem_ball]
    have ht := dist_triangle (z+v) z x
    rw [dist_eq_norm (z+v) z,add_sub_cancel_left] at ht
    linarith only [ht,mem_ball.mp hz,hv,hs]
  have diff (a : E) (ha : a ∈ ball x R) (b : E) (hb : ‖b‖ < r) :
      f (a+b)-f a ≤ (A+K*r/2)*‖b‖ := by
    obtain ⟨L,hL,hd⟩ := h a ha
    have h₁ := (le_abs_self _).trans ((L.le_opNorm b).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg b)))
    have h₂ := mul_le_mul_of_nonneg_left hb.le (mul_nonneg hk (norm_nonneg b))
    linarith only [hd b (by linarith),h₁,h₂]
  have he := diff (z+v) hz' (-v) (by rwa [norm_neg])
  rw [add_neg_cancel_right,norm_neg] at he
  exact abs_le.mpr ⟨by linarith only [he],
    diff z (ball_subset_ball (by linarith : r ≤ R) hz) v hv⟩

theorem smaller_radius (hR : 0 < R) (hA : A < 1) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ R ∧ A+K*r/2 < 1 := by
  have h : ContinuousAt (fun r : ℝ => A+K*r/2) 0 := by fun_prop
  have he := h.eventually (gt_mem_nhds (show A+K*0/2 < 1 by simpa using hA))
  obtain ⟨r,hr,h₂,h₃⟩ := (eventually_mem_set.mpr
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)) |>.and
      (((eventually_mem_set.mpr (gt_mem_nhds (half_pos hR))).and he).filter_mono
        nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,by linarith only [show r < R/2 from h₂],h₃⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
theorem smooth_second (hf : Continuous f) (h : SupportsOn f x R K A) (hR : 0 < R)
    (j : ℕ) (hj : (kernel (E:=E) j).rOut ≤ R) (v : E) :
    fderiv ℝ (fderiv ℝ (smooth μ f j)) x v v ≤ K * ‖v‖^2 := by
  apply second_bound (smooth_order μ hf j 2) x v
  have ht : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds (show ‖(0:ℝ) • v‖ < R by simpa))] with t ht
  apply smooth_midpoint μ hf j _ (t • v) ht
  intro z hz
  obtain ⟨L,_,hd⟩ := h z (ball_subset_ball hj hz)
  exact ⟨L,hd⟩

end BoundaryArea.Weak
