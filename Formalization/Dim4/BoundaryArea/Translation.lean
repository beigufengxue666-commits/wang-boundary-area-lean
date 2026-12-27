import BoundaryArea.Energy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-! 平移不变性给出紧支撑函数沿固定方向的导数积分为零。不预设 Stokes 公式。 -/
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace BoundaryArea.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem translation (u : E) (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
    (sf : HasCompactSupport f) (sg : HasCompactSupport g)
    (hd : ∀ x : E, ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • u)) (g (x+t • u)) t) :
    ∫ x, g x ∂μ = 0 := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from sg).isBounded.subset_closedBall (0:E)
  let B := closedBall (0:E) (R+‖u‖)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hg.continuousOn
  let F := fun t : ℝ => fun x : E => f (x+t • u)
  let G := fun t : ℝ => fun x : E => g (x+t • u)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ ball (0:ℝ) 1,
      ‖G t x‖ ≤ B.indicator (fun _ => |C|) x := by
    refine Eventually.of_forall fun x t ht => ?_
    by_cases hz : g (x+t • u) = 0
    · simp only [G,hz,norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg C) _
    have hs := hR (subset_tsupport g hz)
    have hx : x ∈ B := by
      rw [mem_ball,dist_zero_right] at ht
      apply mem_closedBall.mpr
      apply le_trans (dist_triangle x (x+t • u) 0)
      rw [dist_comm x,dist_eq_norm,add_sub_cancel_left,norm_smul]
      exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht.le)
        (mem_closedBall.mp hs)).trans_eq (add_comm _ _)
    rw [indicator_of_mem hx]
    exact (hC _ hs).trans (le_abs_self C)
  have hzero : F 0 = f := by ext; simp [F]
  have hgzero : G 0 = g := by ext; simp [G]
  have hv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=G) zero_lt_one
    (Eventually.of_forall fun t => (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by rw [hzero]; exact hf.integrable_of_hasCompactSupport sf)
    (by rw [hgzero]; exact hg.aestronglyMeasurable)
    hbound ((integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet)
    (Eventually.of_forall fun x t _ => hd x t)).2
  have he : (fun t => ∫ x, F t x ∂μ) = (fun _ : ℝ => ∫ x, f x ∂μ) :=
    funext fun t => integral_add_right_eq_self f (t • u)
  rw [he,hgzero] at hv
  exact hv.unique (hasDerivAt_const _ _)

end BoundaryArea.Weak
