import BoundaryArea.PolarFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! 从单位初速度和时间重建极坐标端点映射。这里在非零射线上微分。 -/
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

def polarInput (x : E) (L : U →L[ℝ] E) (y : U) :=
  ((x,L (‖y‖⁻¹ • y)),‖y‖)

def polarEnd (Φ : (E × E) × ℝ → E × E) (x : E) (L : U →L[ℝ] E) (y : U) :=
  (Φ (polarInput x L y)).1

theorem polar_input (hs : 0 < s) (hθ : ‖θ‖ = 1) (hL : L θ = v) (x : E) :
    polarInput x L (s • θ) = ((x,v),s) := by
  simp only [polarInput,norm_smul,Real.norm_eq_abs,abs_of_pos hs,hθ,mul_one,
    inv_smul_smul₀ hs.ne',hL]

theorem polar_end (hs : 0 < s) (hθ : ‖θ‖ = 1) (hL : L θ = v)
    (Φ : (E × E) × ℝ → E × E) (x : E) :
    polarEnd Φ x L (s • θ) = track Φ x v s := by
  rw [polarEnd,polar_input hs hθ hL]
  rfl

theorem polar_diff (hs : 0 < s) (hθ : ‖θ‖ = 1) (hL : L θ = v)
    (h : ContDiffAt ℝ 3 Φ ((x,v),s)) : ContDiffAt ℝ 3 (polarEnd Φ x L) (s • θ) := by
  have hn : s • θ ≠ 0 := smul_ne_zero hs.ne' (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
  have hc : ContDiffAt ℝ 3 (fun z : U => ‖z‖) (s • θ) := contDiffAt_norm ℝ hn
  have ha : ContDiffAt ℝ 3 (polarInput x L) (s • θ) :=
    (contDiffAt_const.prodMk (L.contDiff.contDiffAt.comp _
      ((hc.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id))).prodMk hc
  rw [← polar_input hs hθ hL x] at h
  exact (h.comp _ ha).fst

theorem polar_radial (hs : 0 < s) (hθ : ‖θ‖ = 1) (hL : L θ = v)
    (h : ContDiffAt ℝ 3 Φ ((x,v),s)) {g : E → Form E} (hr : Runs g Φ ((x,v),s)) :
    fderiv ℝ (polarEnd Φ x L) (s • θ) θ = rate Φ x v s := by
  have hd : HasDerivAt (fun t : ℝ => t • θ) θ s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const θ
  have ha := (polar_diff hs hθ hL h).differentiableAt (by norm_num)
  refine (ha.hasFDerivAt.comp_hasDerivAt s hd).unique (hr.2.1.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact polar_end ht hθ hL Φ x

theorem turn_norm {w : U} (hθ : ‖θ‖ = 1) (hw : ‖w‖ = 1)
    (ho : inner ℝ θ w = 0) (a : ℝ) : ‖turn θ w a‖ = 1 := by
  have hh : inner ℝ (turn θ w a) (turn θ w a) = 1 :=
    turn_unit (G:=innerSL ℝ) (v:=θ) (w:=w)
      (by change inner ℝ θ θ = 1; rw [real_inner_self_eq_norm_sq,hθ,one_pow])
      (by change inner ℝ w w = 1; rw [real_inner_self_eq_norm_sq,hw,one_pow])
      ho ((real_inner_comm _ _).trans ho) a
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (turn θ w a)]

theorem polar_angular {w : U} {W : E} (hs : 0 < s) (hθ : ‖θ‖ = 1)
    (hw : ‖w‖ = 1) (ho : inner ℝ θ w = 0) (hL : L θ = v) (hW : L w = W)
    (h : ContDiffAt ℝ 3 Φ ((x,v),s))
    (ha : DifferentiableAt ℝ (shoot Φ x v W) (0,s)) :
    s • fderiv ℝ (polarEnd Φ x L) (s • θ) w = partialD varDir (shoot Φ x v W) (0,s) := by
  have hd := (turn_initial θ w).const_smul s
  have hh : DifferentiableAt ℝ (polarEnd Φ x L) (s • turn θ w 0) := by
    rw [turn_zero]; exact (polar_diff hs hθ hL h).differentiableAt (by norm_num)
  have hk := hh.hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun a => polarEnd Φ x L (s • turn θ w a))
    (fderiv ℝ (polarEnd Φ x L) (s • turn θ w 0) (s • w)) 0 at hk
  rw [turn_zero,map_smul] at hk
  apply hk.unique
  have he : (fun a => polarEnd Φ x L (s • turn θ w a)) = fun a => shoot Φ x v W (a,s) := by
    funext a
    have hh' : L (turn θ w a) = turn v W a := by simp only [turn,map_add,map_smul,hL,hW]
    exact polar_end hs (turn_norm hθ hw ho a) hh' _ _
  rw [he]
  exact partial_var ha

end BoundaryArea.LC
