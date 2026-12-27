import BoundaryArea.JointOrbit
import BoundaryArea.PathIntegral

/-! 真实流的缩放轨迹满足固定区间的积分方程，且在中心初值趋向常值曲线。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : E → E} {x : E} {Φ : E × ℝ → E}

theorem Orbit.curve_limit (h : Orbit f x Φ) (hf : ContDiffAt ℝ 1 f x) :
    Tendsto (curve Φ) (𝓝 (x,0)) (𝓝 (ContinuousMap.const Time x)) := by
  apply arc_tendsto
  intro s
  have hx : Φ (x,0) = x := h.solve.self_of_nhds.1
  have ht : Tendsto (fun z : (E × ℝ) × Time => (z.1.1,z.1.2*(z.2:ℝ)))
      (𝓝 ((x,0),s)) (𝓝 (x,0)) := by
    simpa using ((continuous_fst.fst.prodMk (continuous_fst.snd.mul
      (continuous_subtype_val.comp continuous_snd))) :
        Continuous (fun z : (E × ℝ) × Time => (z.1.1,z.1.2*(z.2:ℝ)))).tendsto ((x,0),s)
  have H : Tendsto Φ (𝓝 (x,0)) (𝓝 x) := by
    simpa only [hx] using h.continuous.tendsto
  apply (H.comp ht).congr'
  filter_upwards [(continuous_fst.tendsto ((x,0),s)).eventually (h.scaled hf)] with z hz
  exact (hz.curve_apply z.2).symm

theorem Scaled.end_value {z : E × ℝ} (h : Scaled f Φ z) :
    curve Φ z ⟨1,by simp⟩ = Φ z := by rw [h.curve_apply,rescale,mul_one]

variable [CompleteSpace E]

theorem Scaled.equation {z : E × ℝ} (h : Scaled f Φ z) :
    curve Φ z = ContinuousMap.const Time z.1 + z.2 • integrate (applyPath f (curve Φ z)) := by
  let v := applyPath f (curve Φ z)
  have hv (r : Time) : ContinuousAt f (curve Φ z r) := by
    rw [h.curve_apply]; exact h.cont r r.property
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : extend v r = f (rescale Φ z r) := by
    rw [extend_mem v hr]
    unfold v
    rw [path_apply hv,h.curve_apply]
  ext s
  have hd : ∀ r ∈ uIcc (0:ℝ) (s:ℝ),
      HasDerivAt (rescale Φ z) (z.2 • extend v r) r := by
    rw [uIcc_of_le s.property.1]
    intro r hr
    have hm : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans s.property.2⟩
    rw [he r hm]
    exact h.diff r hm
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.smul (extend_cont v)).intervalIntegrable 0 (s:ℝ))
  rw [h.start,intervalIntegral.integral_smul] at ht
  change curve Φ z s = z.1 + z.2 • integrate v s
  rw [h.curve_apply,integrate_eq,ht,add_sub_cancel]

end BoundaryArea.LC.IVP
