import BoundaryArea.SmoothOrbit
import BoundaryArea.SprayOrder

/-! 模型空间上的测地线流。初始位置、初始速度、时间同时变化。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}

def Runs (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (z : (E × E) × ℝ) : Prop :=
  Φ (z.1,0) = z.1 ∧ GeodesicAt g (fun t => (Φ (z.1,t)).1) (fun t => (Φ (z.1,t)).2) z.2

theorem runs_of_orbit (h : IVP.Orbit (spray g) (x,v) Φ) :
    ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), Runs g Φ z := by
  filter_upwards [h.solve] with z hz
  exact ⟨hz.1,(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt _ hz.2,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt _ hz.2⟩

variable [FiniteDimensional ℝ E]

theorem geodesic_flow {n : ℕ} (hn : 1 ≤ n) (hp : Positive (g x))
    (hg : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) g x) (v : E) :
    ∃ Φ, ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ n Φ z ∧ Runs g Φ z := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨Φ,h,h'⟩ := IVP.local_flow hn (spray_order hp hg v)
  exact ⟨Φ,(h'.mono fun _ hz => hz.1).and (runs_of_orbit h)⟩

theorem smooth_geodesic_flow (hp : Positive (g x)) (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    ∃ Φ, ContDiffAt ℝ ∞ Φ ((x,v),0) ∧ ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), Runs g Φ z := by
  haveI := FiniteDimensional.complete ℝ E
  have hs := spray_order (n:=∞) hp (by simpa using hg) v
  obtain ⟨Φ,h⟩ := IVP.choose_orbit (hs.of_le (by simp))
  exact ⟨Φ,h.smooth hs,runs_of_orbit h⟩

theorem MetricAt.flow_one (h : MetricAt g x) (v : E) :
    ∃ Φ, ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z := by
  exact geodesic_flow (n:=1) le_rfl h.pos (by norm_num; exact h.smooth) v

end BoundaryArea.LC
