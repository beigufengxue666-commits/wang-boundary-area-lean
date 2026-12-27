import BoundaryArea.Exponential
import BoundaryArea.CovariantPath

/-! 同一个指数映射的所有足够短的径向曲线，在整个闭区间上满足测地线方程。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

def radial (f : E → E) (v : E) (t : ℝ) := f (t • v)
def radialV (f : E → E) (v : E) (t : ℝ) := fderiv ℝ f (t • v) v

theorem radial_deriv {t : ℝ} (h : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (radial f v) (radialV f v t) t := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  exact h.hasFDerivAt.comp_hasDerivAt _ hd

theorem radial_geodesic {r t : ℝ} {w : E}
    {Φ : (E × E) × ℝ → E × E} (he : r • w = v)
    (ha : ∀ᶠ s in 𝓝 t, f ((r*s) • w) = track Φ x w (r*s) ∧
      Runs g Φ ((x,w),r*s) ∧ DifferentiableAt ℝ f (s • v)) :
    GeodesicAt g (radial f v) (radialV f v) t := by
  have hc : radial f v =ᶠ[𝓝 t] fun s => (rephase Φ x w r s).1 := by
    filter_upwards [ha] with s hs
    rw [radial,← he,smul_smul,mul_comm]
    exact hs.1
  have hv : radialV f v =ᶠ[𝓝 t] fun s => (rephase Φ x w r s).2 := by
    filter_upwards [ha,eventually_eventually_nhds.mpr hc] with s hs hh
    have hd := rephase_deriv hs.2.1
    exact (radial_deriv hs.2.2).unique
      (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq hh)
  have hd := rephase_deriv ha.self_of_nhds.2.1
  refine ⟨radial_deriv ha.self_of_nhds.2.2,?_⟩
  rw [hc.eq_of_nhds,hv.eq_of_nhds]
  exact ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq hv

variable [FiniteDimensional ℝ E]

theorem ExpGerm.rays (h : ExpGerm g x f) (hg : MetricAt g x) (hc : ContDiffAt ℝ 2 f 0) :
    ∀ᶠ w in 𝓝 (0:E), ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (t • w) ∧
      MetricAt g (radial f w t) ∧ GeodesicAt g (radial f w) (radialV f w) t := by
  obtain ⟨Φ,hΦ⟩ := hg.flow_one 0
  have ht : Tendsto (fun z : E × ℝ => ((x,z.1),z.2)) (𝓝 (0,0)) (𝓝 ((x,(0:E)),(0:ℝ))) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd |>.tendsto _
  have hn := (h.agrees hΦ).and (ht.eventually hΦ)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hu : ∀ᶠ y in 𝓝 (0:E), ContDiffAt ℝ 2 f y ∧ MetricAt g (f y) :=
    (hc.eventually (by simp)).and (hc.continuousAt.eventually (by rw [h.origin]; exact hg.eventually))
  have hk : ∀ᶠ w in 𝓝 (0:E), ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (t • w) ∧ MetricAt g (f (t • w)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hs : Tendsto (fun z : E × ℝ => z.2 • z.1) (𝓝 (0,t)) (𝓝 (0:E)) := by
      simpa using (show Continuous (fun z : E × ℝ => z.2 • z.1) from
        continuous_snd.smul continuous_fst).tendsto (0,t)
    exact hs.eventually hu
  have hr' : ∀ᶠ w in 𝓝 (0:E), r⁻¹ • w ∈ ball (0:E) δ :=
    (continuous_const.smul continuous_id : Continuous (fun w : E => r⁻¹ • w)).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simp [hδ]))
  filter_upwards [hk,hr'] with w hw hw'
  intro t ht'
  have hd := (hw t ht').1
  refine ⟨hd,(hw t ht').2,radial_geodesic (Φ:=Φ) (x:=x) (smul_inv_smul₀ hr.ne' w) ?_⟩
  have hm : (r⁻¹ • w,r*t) ∈ ball ((0:E),(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hw',?_⟩
    change dist (r*t) (0:ℝ) < δ
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le ht'.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le ht'.2) (half_lt_self hδ)
  have hh : ContinuousAt (fun s : ℝ => (r⁻¹ • w,r*s)) t :=
    continuousAt_const.prodMk_nhds (continuousAt_const.mul continuousAt_id)
  have h₀ : ContinuousAt (fun s : ℝ => s • w) t := continuousAt_id.smul continuousAt_const
  filter_upwards [hh.preimage_mem_nhds (isOpen_ball.mem_nhds hm),h₀.eventually (hd.eventually (by simp))]
    with s hs hs'
  exact ⟨(hb (r⁻¹ • w,r*s) hs).1,(hb (r⁻¹ • w,r*s) hs).2.2,hs'.differentiableAt (by norm_num)⟩

end BoundaryArea.LC
