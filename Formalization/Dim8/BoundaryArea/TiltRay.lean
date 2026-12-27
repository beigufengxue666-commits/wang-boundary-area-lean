import BoundaryArea.ExpRays
import BoundaryArea.AngularFields

/-! 变分取初速度 v+a b，求其在 a=0 的两个方向导数。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

def GoodRay (g : E → Form E) (f : E → E) (v : E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (t • v) ∧
    MetricAt g (radial f v t) ∧ GeodesicAt g (radial f v) (radialV f v) t

theorem fixed_derivative {F : ℝ → ℝ} {a : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F a t) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    F t - F 0 = t * a := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (show ContinuousOn F (Icc 0 t) from fun s hs =>
      (h s (Icc_subset_Icc_right ht.2 hs)).continuousAt.continuousWithinAt)
    (fun s hs => h s ⟨hs.1.le,hs.2.le.trans ht.2⟩)
    ((continuous_const (y:=a)).intervalIntegrable _ _)
  simpa using he.symm

variable [FiniteDimensional ℝ E]

theorem GoodRay.speed (h : GoodRay g f v) (he : ExpGerm g x f)
    (hg : MetricAt g x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g (radial f v t) (radialV f v t) (radialV f v t) = g x v v := by
  have hd := fixed_derivative (fun s hs => (h s hs).2.2.speed_deriv (h s hs).2.1) ht
  have h₀ := (h 0 (left_mem_Icc.mpr zero_le_one)).1
  rw [zero_smul] at h₀
  have hf := (he.derivative hg (h₀.differentiableAt (by norm_num))).fderiv
  rw [mul_zero] at hd
  simpa only [radial,radialV,zero_smul,he.origin,hf,ContinuousLinearMap.id_apply]
    using sub_eq_zero.mp hd

def tilt (f : E → E) (v b : E) (z : ℝ × ℝ) := f (z.2 • (v + z.1 • b))

omit [FiniteDimensional ℝ E] in
theorem tilt_smooth {s a : ℝ} {b : E} (h : ContDiffAt ℝ 2 f (s • (v + a • b))) :
    ContDiffAt ℝ 2 (tilt f v b) (a,s) :=
  h.comp (a,s) (contDiffAt_snd.smul (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)))

omit [FiniteDimensional ℝ E] in
theorem tilt_time {s a : ℝ} {b : E} (h : ContDiffAt ℝ 2 f (s • (v + a • b))) :
    partialD timeDir (tilt f v b) (a,s) = radialV f (v + a • b) s :=
  (partial_time ((tilt_smooth h).differentiableAt (by norm_num))).unique
    (radial_deriv (h.differentiableAt (by norm_num)))

omit [FiniteDimensional ℝ E] in
theorem tilt_data (h : GoodRay g f v) (b : E) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (tilt f v b) (0,s) ∧
    partialD timeDir (tilt f v b) (0,s) = radialV f v s ∧
    partialD varDir (tilt f v b) (0,s) = fderiv ℝ f (s • v) (s • b) ∧
    nabla g (tilt f v b) timeDir (partialD timeDir (tilt f v b)) (0,s) = 0 := by
  have he : v + (0:ℝ) • b = v := by simp
  have hh := (h s hs).1
  have hc : ContDiffAt ℝ 2 (tilt f v b) (0,s) := tilt_smooth (by rw [he]; exact hh)
  have ht : partialD timeDir (tilt f v b) (0,s) = radialV f v s :=
    (tilt_time (by rw [he]; exact hh)).trans (by rw [he])
  refine ⟨hc,ht,?_,?_⟩
  · have hd : HasDerivAt (fun a : ℝ => s • (v + a • b)) (s • b) 0 := by
      simpa only [one_smul, Pi.smul_def] using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v).const_smul s
    have ha : HasFDerivAt f (fderiv ℝ f (s • v)) (s • (v + (0:ℝ) • b)) := by
      rw [he]; exact (hh.differentiableAt (by norm_num)).hasFDerivAt
    exact (partial_var (hc.differentiableAt (by norm_num))).unique (ha.comp_hasDerivAt 0 hd)
  · have h₁ := partial_time ((partialD_smooth timeDir hc).differentiableAt le_rfl)
    have h₂ : (fun r => partialD timeDir (tilt f v b) (0,r)) =ᶠ[𝓝 s] radialV f v := by
      have hu : ContinuousAt (fun r : ℝ => r • v) s := continuousAt_id.smul continuousAt_const
      filter_upwards [hu.eventually (hh.eventually (by simp))] with r hr
      exact (tilt_time (by rw [he]; exact hr)).trans (by rw [he])
    have h₃ := h₁.unique ((h s hs).2.2.2.congr_of_eventuallyEq h₂)
    have h₄ : tilt f v b (0,s) = radial f v s := by simp [tilt,radial]
    rw [nabla,h₃,ht,h₄,neg_add_cancel]

end BoundaryArea.LC
