import BoundaryArea.GeoDependence
import BoundaryArea.GaussRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! 同一支流沿初速度球面上的大圆给出的坐标变分。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {x v w : E} {c V : ℝ × ℝ → E} {Φ : (E × E) × ℝ → E × E}

def turn (v w : E) (a : ℝ) := Real.cos a • v + Real.sin a • w

theorem turn_zero (v w : E) : turn v w 0 = v := by simp [turn]

theorem turn_initial (v w : E) : HasDerivAt (turn v w) w 0 := by
  simpa [turn] using ((Real.hasDerivAt_cos 0).smul_const v).add
    ((Real.hasDerivAt_sin 0).smul_const w)

theorem turn_smooth (v w : E) : ContDiff ℝ 3 (turn v w) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem turn_unit {G : Form E} (hv : G v v = 1) (hw : G w w = 1)
    (hvw : G v w = 0) (hwv : G w v = 0) (a : ℝ) : G (turn v w a) (turn v w a) = 1 := by
  simp only [turn,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,hv,hw,hvw,hwv,smul_eq_mul]
  nlinarith [Real.sin_sq_add_cos_sq a]

def shoot (Φ : (E × E) × ℝ → E × E) (x v w : E) (z : ℝ × ℝ) :=
  (Φ ((x,turn v w z.1),z.2)).1

def shootV (Φ : (E × E) × ℝ → E × E) (x v w : E) (z : ℝ × ℝ) :=
  (Φ ((x,turn v w z.1),z.2)).2

structure Angular (g : E → Form E) (x v w : E) (c V : ℝ × ℝ → E) : Prop where
  smooth : ContDiffAt ℝ 3 c (0,0)
  velocity : ContDiffAt ℝ 3 V (0,0)
  initial : ∀ᶠ a in 𝓝 (0:ℝ), c (a,0) = x ∧ V (a,0) = turn v w a
  equation : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),
    GeodesicAt g (fun t => c (z.1,t)) (fun t => V (z.1,t)) z.2

theorem shoot_angular (h : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 3 Φ z ∧ Runs g Φ z)
    (w : E) : Angular g x v w (shoot Φ x v w) (shootV Φ x v w) := by
  let R := fun z : ℝ × ℝ => ((x,turn v w z.1),z.2)
  have hs : ContDiff ℝ 3 R :=
    (contDiff_const.prodMk ((turn_smooth v w).comp contDiff_fst)).prodMk contDiff_snd
  have h₀ : R (0,0) = ((x,v),0) := by simp [R,turn_zero]
  have hh := h.self_of_nhds.1
  rw [← h₀] at hh
  have hc := hh.comp ((0:ℝ),(0:ℝ)) hs.contDiffAt
  have ht := hs.continuous.tendsto ((0:ℝ),(0:ℝ))
  rw [h₀] at ht
  have hg := ht.eventually h
  refine ⟨hc.fst,hc.snd,?_,?_⟩
  · have hk : Tendsto (fun a : ℝ => (a,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hk.eventually hg] with a ha
    exact ⟨congrArg Prod.fst ha.2.1,congrArg Prod.snd ha.2.1⟩
  · exact hg.mono fun _ hz => hz.2.2

end BoundaryArea.LC
