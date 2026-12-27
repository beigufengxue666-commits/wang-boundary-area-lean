import BoundaryArea.AngularLaunch

/-! 从同一支流求偏导，核对速度、测地线族方程及初值。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {x v w : E} {c V : ℝ × ℝ → E} {Φ : (E × E) × ℝ → E × E}

theorem partial_time {z : ℝ × ℝ} (hc : DifferentiableAt ℝ c z) :
    HasDerivAt (fun t => c (z.1,t)) (partialD timeDir c z) z.2 :=
  hc.hasFDerivAt.comp_hasDerivAt _ (show HasDerivAt (fun s => (z.1,s)) timeDir z.2 from
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))

theorem partial_var {z : ℝ × ℝ} (hc : DifferentiableAt ℝ c z) :
    HasDerivAt (fun a => c (a,z.2)) (partialD varDir c z) z.1 :=
  hc.hasFDerivAt.comp_hasDerivAt _ (show HasDerivAt (fun s => (s,z.2)) varDir z.1 from
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

namespace Angular
variable (h : Angular g x v w c V)
include h

theorem speed : partialD timeDir c =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] V := by
  filter_upwards [h.smooth.eventually (by simp),h.equation] with z hc hz
  exact (partial_time (hc.differentiableAt (by norm_num))).unique hz.1

theorem parallel_velocity :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), nabla g c timeDir (partialD timeDir c) z = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h.speed,h.velocity.eventually (by simp),
    h.equation] with z hs hv hz
  have he := (partial_time (hv.differentiableAt (by norm_num))).unique hz.2
  rw [nabla_local hs,nabla,he,hs.self_of_nhds,neg_add_cancel]

theorem base : c (0,0) = x := h.initial.self_of_nhds.1

theorem start_v : partialD timeDir c (0,0) = v := by
  rw [h.speed.self_of_nhds,h.initial.self_of_nhds.2,turn_zero]

theorem start_y : partialD varDir c (0,0) = 0 := by
  exact (partial_var (h.smooth.differentiableAt (by norm_num))).unique
    ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (h.initial.mono fun _ ht => ht.1))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem start_dy (hg : MetricAt g x) :
    nabla g c timeDir (partialD varDir c) (0,0) = w := by
  have hh : MetricAt g (c (0,0)) := by rw [h.base]; exact hg
  have he := (partial_var (h.velocity.differentiableAt (by norm_num))).unique
    ((turn_initial v w).congr_of_eventuallyEq (h.initial.mono fun _ ht => ht.2))
  rw [exchange hh (h.smooth.of_le (by norm_num)) timeDir varDir,
    nabla_local h.speed,nabla,h.start_y,map_zero,ContinuousLinearMap.zero_apply,add_zero]
  exact he

theorem jacobi_equation (hg : MetricAt g x) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),
      nabla g c timeDir (nabla g c timeDir (partialD varDir c)) z +
        tensor g (c z) (partialD varDir c z) (partialD timeDir c z) (partialD timeDir c z) = 0 := by
  have hh : MetricAt g (c (0,0)) := by rw [h.base]; exact hg
  filter_upwards [h.smooth.continuousAt.eventually hh.eventually,h.smooth.eventually (by simp),
    eventually_eventually_nhds.mpr h.parallel_velocity] with z hz hc he
  exact jacobi hz hc varDir timeDir he

end Angular
end BoundaryArea.LC
