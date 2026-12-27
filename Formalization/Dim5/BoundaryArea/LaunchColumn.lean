import BoundaryArea.LaunchMatrix
import BoundaryArea.AngularNormal

/-! 在首个坐标邻域内，由光滑流生成每个角向 Jacobi 列。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {m : ℕ} {x v : E} {e : Fin m → E} {F : Fin m → ℝ → E} {Φ : (E × E) × ℝ → E × E}

namespace Launched
variable (d : Launched g Φ x v e F)
include d

theorem center (j : Fin m) (t : ℝ) :
    shoot Φ x v (e j) (0,t) = track Φ x v t := by
  have _h := d.regular
  simp only [shoot,turn_zero,track]

theorem time (j : Fin m) :
    ∀ᶠ t in 𝓝 (0:ℝ), partialD timeDir (shoot Φ x v (e j)) (0,t) = rate Φ x v t := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (d.angular j).speed] with t ht'
  rw [ht']
  simp [shootV,turn_zero,rate]

theorem parallel_at (j i : Fin m) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun z : ℝ × ℝ => F i z.2) (0,t) ∧
      nabla g (shoot Φ x v (e j)) timeDir (fun z => F i z.2) (0,t) = 0 :=
  frame_plane (d.parallel i) (track_geo d.regular) (d.center j) (d.time j)

variable [FiniteDimensional ℝ E]

theorem expand (hd : Module.finrank ℝ E = m+1) (j : Fin m) :
    ∀ᶠ t in 𝓝 (0:ℝ), partialD varDir (shoot Φ x v (e j)) (0,t) =
      assemble (fun i => F i t) (fun i => variationJ g Φ x v e F t i j) := by
  obtain ⟨hv,hw,hvw⟩ := ortho_launch d.ortho j
  have h := (d.angular j).normal d.metric hv hw hvw
  filter_upwards [h,d.time j,d.frame] with t hh ht ho
  rw [radialPair,ht,d.center] at hh
  exact transverse_expand hd ho hh

theorem columns (hd : Module.finrank ℝ E = m+1) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin m,
      Column g (track Φ x v t) (variationJ g Φ x v e F) (variationK g Φ x v F t) t j := by
  apply eventually_all.mpr
  intro j
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hp := eventually_all.mpr (d.parallel_at j)
  have h := d.angular j
  filter_upwards [d.time j,d.frame,ht.eventually (h.smooth.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr h.parallel_velocity),
    eventually_eventually_nhds.mpr hp,eventually_eventually_nhds.mpr (d.frame.and (d.expand hd j))]
    with t hv ho hc he h₁ h₂
  refine ⟨shoot Φ x v (e j),fun i z => F i z.2,d.center j t,?_,hc,he,
    fun i => h₁.mono fun _ h' => h' i,?_,?_⟩
  · rw [hv]; exact ho
  · filter_upwards [h₂] with s hs
    rw [d.center]
    exact ⟨transverse_ortho hs.1,hs.2⟩
  · rw [d.center,hv]
    rfl

end Launched
end BoundaryArea.LC
