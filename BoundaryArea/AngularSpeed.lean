import BoundaryArea.AngularLaunch
import BoundaryArea.ParallelFrame

/-! 等速性对整族成立，初速度可以沿角参数变化。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {x v w : E} {c V : ℝ × ℝ → E} {Φ : (E × E) × ℝ → E × E}

open Metric

theorem constant_slices {D : ℝ × ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), HasDerivAt (fun t => D (z.1,t)) 0 z.2) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), D z = D (z.1,0) := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds ((0:ℝ),(0:ℝ)) hr] with z hz
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  have hd (s : ℝ) (hs : s ∈ ball (0:ℝ) r) : HasDerivAt (fun t => D (z.1,t)) 0 s :=
    hb (z.1,s) (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hz.1,hs⟩)
  apply (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero (f:=fun t => D (z.1,t))
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) _ (show z.2 ∈ ball 0 r from hz.2)
      (mem_ball_self hr)
  intro s hs
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)]
  ext
  simp [← deriv_fderiv,(hd s hs).deriv]

theorem Angular.speed_one [FiniteDimensional ℝ E] (h : Angular g x v w c V)
    (hg : MetricAt g x) (hv : g x v v = 1) (hw : g x w w = 1)
    (hvw : g x v w = 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), g (c z) (V z) (V z) = 1 := by
  let D := fun z => g (c z) (V z) (V z)
  have hx : c (0,0) = x := h.initial.self_of_nhds.1
  have hc : Tendsto c (𝓝 (0,0)) (𝓝 x) := by simpa only [hx] using h.smooth.continuousAt.tendsto
  have ht : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), HasDerivAt (fun t => D (z.1,t)) 0 z.2 := by
    filter_upwards [h.equation,hc.eventually hg.eventually] with z hz hm
    exact hz.speed_deriv hm
  filter_upwards [constant_slices ht,(continuous_fst.tendsto ((0:ℝ),(0:ℝ))).eventually h.initial]
    with z hz hi
  change D z = 1
  rw [hz]
  unfold D
  rw [hi.1,hi.2]
  exact turn_unit hv hw hvw ((hg.pos.symm w v).trans hvw) _

end BoundaryArea.LC
