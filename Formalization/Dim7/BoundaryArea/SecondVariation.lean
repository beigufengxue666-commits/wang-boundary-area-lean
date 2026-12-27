import BoundaryArea.TensorSymmetry
import BoundaryArea.DensityDerivative
import BoundaryArea.IndexSum

/-! 二阶导数与指标型的逐点被积函数。横向加速度在中心线上恒为零即可。 -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {c : ℝ × ℝ → E} {t : ℝ}

omit [FiniteDimensional ℝ E] in
theorem center_zero {A : ℝ × ℝ → E} (ha : DifferentiableAt ℝ A (0,t))
    (hz : ∀ᶠ s in 𝓝 t, A (0,s) = 0) (g : E → Form E) (c : ℝ × ℝ → E) :
    nabla g c timeDir A (0,t) = 0 := by
  have hd : HasDerivAt (fun s => ((0:ℝ),s)) timeDir t :=
    (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
  have he : HasDerivAt (fun s => A (0,s)) (partialD timeDir A (0,t)) t :=
    ha.hasFDerivAt.comp_hasDerivAt t hd
  have h₀ := he.unique ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq hz)
  rw [nabla,h₀,hz.self_of_nhds,map_zero,add_zero]

theorem second_variation (d : Density) (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 3 c (0,t))
    (hv : ∀ᶠ a in 𝓝 (0:ℝ), d.value a t = (1 + velocitySquare g c (a,t))/2)
    (hz : ∀ᶠ s in 𝓝 t, nabla g c varDir (partialD varDir c) (0,s) = 0) :
    let x := c (0,t)
    let V := partialD timeDir c (0,t)
    let Y := partialD varDir c (0,t)
    let Z := nabla g c timeDir (partialD varDir c) (0,t)
    d.second 0 t = g x Z Z - g x (tensor g x Y V V) Y := by
  dsimp only
  have h₂ : ContDiffAt ℝ 2 c (0,t) := hc.of_le (by norm_num)
  have ha := (nabla_diff h h₂ (partialD_two varDir hc) varDir).differentiableAt le_rfl
  have h₀ := center_zero ha hz g c
  have hk := h.tensor_skew (partialD varDir c (0,t)) (partialD timeDir c (0,t))
    (partialD varDir c (0,t)) (partialD timeDir c (0,t))
  rw [h.pos.symm (partialD varDir c (0,t))] at hk
  rw [density_second d (velocitySquare_smooth h hc) hv,velocitySquare,
    second_energy h h₂ (partialD_two timeDir hc),energy_accel h hc,h₀,add_zero,
    exchange h h₂ varDir timeDir]
  unfold tensor at *
  linarith only [hk]

end BoundaryArea.LC
