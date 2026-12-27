import BoundaryArea.ParamEnergy
import BoundaryArea.GeoSpray
import BoundaryArea.CurvatureForm

/-! # 沿曲线的协变微分及度量求导公式 -/
noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Filter Topology Set
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → Form E} {x : E} {t : ℝ} {c X Y : ℝ → E} {u a b : E}

def covD (g : E → Form E) (c X : ℝ → E) (t : ℝ) :=
  along (gamma g (c t)) (deriv c t) (X t) (deriv X t)

theorem covD_value (hc : HasDerivAt c u t) (hx : HasDerivAt X a t) (g : E → Form E) :
    covD g c X t = a + gamma g (c t) u (X t) := by
  rw [covD,along,hc.deriv,hx.deriv]

theorem covD_add (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t)
    (g : E → Form E) (c : ℝ → E) :
    covD g c (X+Y) t = covD g c X t + covD g c Y t := by
  simp only [covD,along,deriv_add hx hy,Pi.add_apply,map_add]
  abel

theorem covD_leibniz {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t)
    (hx : DifferentiableAt ℝ X t) (g : E → Form E) (c : ℝ → E) :
    covD g c (fun s => f s • X s) t = deriv f t • X t + f t • covD g c X t := by
  have hd : HasDerivAt (fun s => f s • X s) (deriv f t • X t + f t • deriv X t) t :=
    by rw [add_comm]; exact hf.hasDerivAt.smul hx.hasDerivAt
  simp only [covD,along,hd.deriv,map_smul,smul_add,add_assoc]

variable [FiniteDimensional ℝ E]

theorem metric_along (h : MetricAt g (c t)) (hc : DifferentiableAt ℝ c t)
    (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t) :
    HasDerivAt (fun s => g (c s) (X s) (Y s))
      (g (c t) (covD g c X t) (Y t) + g (c t) (X t) (covD g c Y t)) t := by
  have hd := (pairing_diff h hc hx hy).hasDerivAt
  have he := pairing_rule h hc hx hy 1
  have ha : HasDerivAt (pairing g c X Y) (partialD 1 (pairing g c X Y) t) t := hd
  rw [he] at ha
  exact ha

omit [FiniteDimensional ℝ E] in
theorem GeodesicAt.parallel {v : ℝ → E} (h : GeodesicAt g c v t) :
    covD g c v t = 0 := by rw [covD_value h.1 h.2,neg_add_cancel]

theorem GeodesicAt.speed_deriv {v : ℝ → E} (h : GeodesicAt g c v t)
    (hg : MetricAt g (c t)) : HasDerivAt (fun s => g (c s) (v s) (v s)) 0 t := by
  have he := metric_along hg h.1.differentiableAt h.2.differentiableAt h.2.differentiableAt
  simpa only [h.parallel,map_zero,zero_apply,add_zero] using he

end BoundaryArea.LC
