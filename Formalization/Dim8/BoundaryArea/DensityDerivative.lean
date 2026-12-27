import BoundaryArea.ParamEnergy
import BoundaryArea.Energy

/-! 识别原稿能量密度的一阶和二阶导数。仅要求在所考察点附近与速度平方相符。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC

abbrev varDir : ℝ × ℝ := (1,0)
abbrev timeDir : ℝ × ℝ := (0,1)

theorem slice_derivative {f : ℝ × ℝ → ℝ} {a t : ℝ}
    (h : DifferentiableAt ℝ f (a,t)) :
    HasDerivAt (fun s => f (s,t)) (partialD varDir f (a,t)) a := by
  have hi : HasDerivAt (fun s => (s,t)) varDir a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a t)
  exact h.hasFDerivAt.comp_hasDerivAt a hi

theorem density_second (d : Radial.Density) {f : ℝ × ℝ → ℝ} {t : ℝ}
    (h : ContDiffAt ℝ 2 f (0,t))
    (hv : ∀ᶠ a in 𝓝 (0:ℝ), d.value a t = (1+f (a,t))/2) :
    d.second 0 t = partialD varDir (partialD varDir f) (0,t) / 2 := by
  have ht : Tendsto (fun a : ℝ => (a,t)) (𝓝 0) (𝓝 (0,t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun a => d.first a t) =ᶠ[𝓝 0] fun a => partialD varDir f (a,t) / 2 := by
    filter_upwards [ht.eventually (h.eventually (by simp)),eventually_eventually_nhds.mpr hv]
      with a ha he
    have hd := ((slice_derivative (ha.differentiableAt (by norm_num))).const_add 1).div_const 2
    exact (d.d₁ a t).unique (hd.congr_of_eventuallyEq he)
  have hd := (slice_derivative ((partialD_smooth varDir h).differentiableAt le_rfl)).div_const 2
  exact (d.d₂ 0 t).unique (hd.congr_of_eventuallyEq he)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {c : ℝ × ℝ → E} {t : ℝ}

def velocitySquare (g : E → Form E) (c : ℝ × ℝ → E) :=
  pairing g c (partialD timeDir c) (partialD timeDir c)

theorem velocitySquare_smooth (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 3 c (0,t)) :
    ContDiffAt ℝ 2 (velocitySquare g c) (0,t) := by
  have hv := partialD_two timeDir hc
  exact ((h.smooth.comp (0,t) (hc.of_le (by norm_num))).clm_apply hv).clm_apply hv

end BoundaryArea.LC
