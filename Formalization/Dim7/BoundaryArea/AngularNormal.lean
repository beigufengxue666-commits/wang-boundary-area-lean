import BoundaryArea.AngularFields
import BoundaryArea.AngularSpeed
import BoundaryArea.TransverseExpand

/-! 由单位方向球上的变分推出径向正交。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {x v w : E} {c V : ℝ × ℝ → E} {Φ : (E × E) × ℝ → E × E}

variable [FiniteDimensional ℝ E]

theorem Angular.normal (h : Angular g x v w c V) (hg : MetricAt g x)
    (hv : g x v v = 1) (hw : g x w w = 1) (hvw : g x v w = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), radialPair g c t = 0 := by
  have hz : radialPair g c 0 = 0 := by
    rw [radialPair,h.start_y,map_zero,ContinuousLinearMap.zero_apply]
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), velocitySquare g c z = 1 := by
    filter_upwards [h.speed_one hg hv hw hvw,h.speed] with z h₁ h₂
    rw [velocitySquare,pairing,h₂]
    exact h₁
  have hx : MetricAt g (c (0,0)) := by rw [h.base]; exact hg
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (radialPair g c) 0 t := by
    filter_upwards [ht.eventually h.parallel_velocity,ht.eventually (h.smooth.eventually (by simp)),
      ht.eventually (h.smooth.continuousAt.eventually hx.eventually),
      ht.eventually (eventually_eventually_nhds.mpr he)] with t hp hc hm h₁
    have hc₂ : ContDiffAt ℝ 2 c (0,t) := hc.of_le (by norm_num)
    have hk := radial_derivative hm hc₂ hp
    have ha : Tendsto (fun a : ℝ => (a,t)) (𝓝 0) (𝓝 (0,t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have h₀ := (slice_derivative (velocitySquare_diff hm hc₂)).unique
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq (ha.eventually h₁))
    rw [h₀,zero_div] at hk
    exact hk
  exact (const_germ hd).mono fun _ h' => h'.trans hz

omit [FiniteDimensional ℝ E] in
theorem ortho_launch {m : ℕ} {e : Fin m → E} {G : Form E}
    (ho : Ortho G (Fin.cons v e)) (j : Fin m) :
    G v v = 1 ∧ G (e j) (e j) = 1 ∧ G v (e j) = 0 := by
  exact ⟨by simpa using ho 0 0,by simpa using ho j.succ j.succ,
    by simpa using ho 0 j.succ⟩

end BoundaryArea.LC
