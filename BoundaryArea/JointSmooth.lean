import BoundaryArea.UniformImplicit
import BoundaryArea.GeoDependence

/-! 单一开邻域内的无穷阶联合光滑性。假设向量场在开邻域内光滑。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

namespace IVP
variable [CompleteSpace E] {f : E → E} {Φ : E × ℝ → E}

theorem Orbit.joint (h : Orbit f x Φ) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ Φ z := by
  let u := ContinuousMap.const Time x
  let A := fun v : Arc E => integrate (applyPath f v)
  let b := fun z : E × ℝ => ContinuousMap.const Time z.1
  have h₁ : ContDiffAt ℝ 1 f x := hf.self_of_nhds.of_le (by simp)
  have ha : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ A v := by
    filter_upwards [path_near (u:=u) (P:=fun y => ContDiffAt ℝ ∞ f y) (fun _ => hf)] with v hv
    exact linear_after (Z:=Arc E) (path_smooth hv) integrate
  have hb (z) : ContDiffAt ℝ ∞ b z :=
    linear_after (Z:=Arc E) contDiffAt_fst (ContinuousLinearMap.const ℝ Time)
  have hd : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ (curve Φ) z :=
    scaled_smooth_near (t:=Prod.snd) (b:=b) ha (Eventually.of_forall fun _ => contDiffAt_snd)
      (Eventually.of_forall hb) rfl rfl (h.curve_limit h₁)
      ((h.scaled h₁).mono fun _ hz => hz.equation)
  filter_upwards [hd,eventually_eventually_nhds.mpr (h.scaled h₁)] with z hz he
  have hd' := linear_after (Z:=E) hz (ContinuousMap.evalCLM ℝ (⟨1,by simp⟩ : Time))
  exact hd'.congr_of_eventuallyEq (he.mono fun _ hh => hh.end_value.symm)

end IVP

theorem joint_geodesic_flow [FiniteDimensional ℝ E] {g : E → Form E}
    (hm : MetricAt g x) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (v : E) :
    ∃ Φ, ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ ∞ Φ z ∧ Runs g Φ z := by
  haveI := FiniteDimensional.complete ℝ E
  have hs : ∀ᶠ q in 𝓝 (x,v), ContDiffAt ℝ ∞ (spray g) q := by
    have ht : Tendsto Prod.fst (𝓝 (x,v)) (𝓝 x) := continuousAt_fst
    filter_upwards [ht.eventually hg,ht.eventually hm.eventually] with q hq hh
    exact spray_order (n:=∞) hh.pos (by simpa using hq) q.2
  obtain ⟨Φ,h⟩ := IVP.choose_orbit (hs.self_of_nhds.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞))
  exact ⟨Φ,(h.joint hs).and (runs_of_orbit h)⟩

end BoundaryArea.LC
