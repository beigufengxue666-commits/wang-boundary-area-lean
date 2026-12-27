import BoundaryArea.ExpSlice
import BoundaryArea.PullPolar

/-! 把原点附近的指数映射与沿固定单位方向求出的拉回度量接合。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {θ : U} {u : Fin m → U} {v : E} {e : Fin m → E}

variable {x : E} {Φ : (E × E) × ℝ → E × E} {L : U →L[ℝ] E} {s : ℝ}

variable {g : E → Form E} {f : E → E}

def pulledMetric (g : E → Form E) (B : U → E) (y a b : U) :=
  g (B y) (fderiv ℝ B y a) (fderiv ℝ B y b)

theorem ExpGerm.polar (h : ExpGerm g x f)
    (hr : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z)
    (hθ : ‖θ‖ = 1) (hL : L θ = v) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → (f ∘ L) =ᶠ[𝓝 (s • θ)] polarEnd Φ x L := by
  have ht : Tendsto (fun t : ℝ => (v,t)) (𝓝 (0:ℝ)) (𝓝 (v,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (h.agrees hr))] with t hh
  intro hp
  let A := fun y : U => (L (‖y‖⁻¹ • y),‖y‖)
  have hn : t • θ ≠ 0 := smul_ne_zero hp.ne' (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
  have hc : ContinuousAt A (t • θ) :=
    (L.continuous.continuousAt.comp ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul
      continuousAt_id)).prodMk_nhds continuousAt_id.norm
  have he : A (t • θ) = (v,t) := by
    simp only [A,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hθ,mul_one,inv_smul_smul₀ hp.ne',hL]
  have ha : Tendsto A (𝓝 (t • θ)) (𝓝 (v,t)) := he ▸ hc.tendsto
  filter_upwards [ha.eventually hh,eventually_ne_nhds hn] with y hy hn'
  change f (‖y‖ • L (‖y‖⁻¹ • y)) = polarEnd Φ x L y at hy
  rwa [← map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn')] at hy

theorem ExpGerm.pull (h : ExpGerm g x f)
    (hr : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z)
    (hθ : ‖θ‖ = 1) (hL : L θ = v) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → ∀ a b : U,
      pulledMetric g (f ∘ L) (s • θ) a b = polarMetric g Φ x L (s • θ) a b := by
  filter_upwards [h.polar hr hθ hL] with t hh
  intro hp a b
  have hn : t • θ ≠ 0 := smul_ne_zero hp.ne' (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
  simp only [pulledMetric,polarMetric,if_neg hn,(hh hp).eq_of_nhds,(hh hp).fderiv_eq (𝕜:=ℝ)]

theorem pull_zero (h : ExpGerm g x f) (hd : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0)
    (hL : ∀ a b, g x (L a) (L b) = inner ℝ a b) (a b : U) :
    pulledMetric g (f ∘ L) 0 a b = inner ℝ a b := by
  have he : HasFDerivAt f (ContinuousLinearMap.id ℝ E) (L 0) := by
    rw [map_zero]; exact hd.hasFDerivAt
  have ha : fderiv ℝ (f ∘ L) 0 = L := (he.comp 0 L.hasFDerivAt).fderiv
  rw [pulledMetric,ha,Function.comp_apply,map_zero,h.origin,hL]

end BoundaryArea.LC
