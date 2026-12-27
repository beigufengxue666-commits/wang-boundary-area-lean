import BoundaryArea.ScaledImplicit
import BoundaryArea.PathSmooth
import BoundaryArea.OrbitEquation

/-! 自治流对初值与时间的联合正则性。每阶均为同一支 Picard 流。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]

variable {f : E → E} {x : E} {Φ : E × ℝ → E}

theorem Orbit.smooth_nat (h : Orbit f x Φ) {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n Φ (x,0) := by
  let u := ContinuousMap.const Time x
  let A := fun v : Arc E => integrate (applyPath f v)
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have h₁ := hf.of_le hn'
  have ha : ContDiffAt ℝ n A u :=
    linear_after (Z:=Arc E) (path_smooth_nat (u:=u) (f:=f) n (fun _ => hf)) integrate
  have hb : ContDiffAt ℝ n (fun z : E × ℝ => ContinuousMap.const Time z.1) (x,0) :=
    linear_after (Z:=Arc E) contDiffAt_fst (ContinuousLinearMap.const ℝ Time)
  have hd : ContDiffAt ℝ n (curve Φ) (x,0) :=
    scaled_implicit hn' ha contDiffAt_snd hb rfl rfl (h.curve_limit h₁)
      ((h.scaled h₁).mono fun _ hz => hz.equation)
  have he := linear_after (Z:=E) hd (ContinuousMap.evalCLM ℝ (⟨1,by simp⟩ : Time))
  exact he.congr_of_eventuallyEq ((h.scaled h₁).mono fun _ hz => hz.end_value.symm)

theorem Orbit.smooth (h : Orbit f x Φ) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ Φ (x,0) := by
  apply contDiffAt_infty.mpr
  intro n
  exact (h.smooth_nat (Nat.succ_pos n) (contDiffAt_infty.mp hf (n+1))).of_le
    (by exact_mod_cast Nat.le_succ n)

theorem local_flow {n : ℕ} (hn : 1 ≤ n) (hf : ContDiffAt ℝ n f x) :
    ∃ Φ, Orbit f x Φ ∧ ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ n Φ z ∧
      Φ (z.1,0) = z.1 ∧ HasDerivAt (fun t => Φ (z.1,t)) (f (Φ z)) z.2 := by
  obtain ⟨Φ,h⟩ := choose_orbit (hf.of_le (by exact_mod_cast hn))
  exact ⟨Φ,h,((h.smooth_nat hn hf).eventually (by simp)).and h.solve⟩

end BoundaryArea.LC.IVP
