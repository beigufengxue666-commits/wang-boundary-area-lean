import BoundaryArea.UnitTangent
import BoundaryArea.MovingLower

/-! 达到单位增速的光滑函数确定任意单位速距离线在图中的导数。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}


theorem metric_tangent (he : EqOn g (metricIn I p) (range I))
    {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ (extChartAt I p).source)
    (hg : MetricAt g (extChartAt I p (γ t))) (hd : ContDiffAt ℝ 3 g (extChartAt I p (γ t)))
    {F : E → ℝ} {v : E}
    (hv : g (extChartAt I p (γ t)) v v = 1)
    (hf : HasFDerivAt F (g (extChartAt I p (γ t)) v) (extChartAt I p (γ t)))
    (hc : ContinuousAt γ t)
    (hs : ∀ᶠ s in 𝓝 t, F (extChartAt I p (γ s)) = s ∧ dist (γ t) (γ s) ≤ |s-t|) :
    HasDerivAt (extChartAt I p ∘ γ) v t := by
  let y := extChartAt I p (γ t)
  obtain ⟨d⟩ := normal_disk hg hd
  let u := d.e.symm ∘ (extChartAt I p ∘ γ)
  have hu : ContinuousAt u t :=
    (d.inverse.continuousAt.comp (continuousAt_extChartAt' ht)).comp hc
  have h₀ : u t = 0 := d.center
  have h₁ : HasFDerivAt d.e (ContinuousLinearMap.id ℝ E) 0 :=
    d.germ.derivative hg (d.smooth.differentiableAt (by norm_num))
  have hf' : HasFDerivAt (F ∘ d.e) (g y v) 0 := by
    have ha : HasFDerivAt F (g y v) (d.e 0) := by rw [d.germ.origin]; exact hf
    exact ha.comp 0 h₁
  have hi : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] d.e ∘ u := by
    filter_upwards [((continuousAt_extChartAt' ht).comp hc).eventually d.inverse_eq] with s h
    exact h.symm
  have h₂ : HasDerivAt u v t := by
    apply unit_tangent hg.pos hv hf' hu h₀
    filter_upwards [hs,hi,hc.eventually (d.moving_lower ht he)] with s h h' hm
    change Real.sqrt (g y (u s) (u s)) ≤ dist (γ t) (γ s) at hm
    refine ⟨(congrArg F h'.symm).trans h.1,?_⟩
    rw [← sq_abs (s-t),← Real.sq_sqrt (hg.pos.nonneg (u s))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm.trans h.2) 2
  rw [← h₀] at h₁
  exact (h₁.comp_hasDerivAt t h₂).congr_of_eventuallyEq hi

end BoundaryArea.LC
