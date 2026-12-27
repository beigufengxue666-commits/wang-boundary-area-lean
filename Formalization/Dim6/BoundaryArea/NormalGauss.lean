import BoundaryArea.TiltRay

/-! 由一阶变分得到指数坐标中的完整高斯引理，包括径向与任意方向的配对。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

variable [FiniteDimensional ℝ E]

theorem tilt_pair (hg : MetricAt g x) (he : ExpGerm g x f)
    (h : ∀ᶠ w in 𝓝 v, GoodRay g f w) (b : E)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (radialPair g (tilt f v b)) (g x b v) s := by
  obtain ⟨hc,_,_,hp⟩ := tilt_data h.self_of_nhds b hs
  have hm : MetricAt g (tilt f v b (0,s)) := by
    simpa only [tilt,radial,zero_smul,add_zero] using (h.self_of_nhds s hs).2.1
  let l := fun a : ℝ => v + a • b
  have hl : HasDerivAt l b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v
  have ht : Tendsto l (𝓝 0) (𝓝 v) := by simpa [l] using hl.continuousAt.tendsto
  have hv : (fun a => velocitySquare g (tilt f v b) (a,s)) =ᶠ[𝓝 0]
      (fun a => g x (l a) (l a)) := by
    filter_upwards [ht.eventually h] with a ha
    rw [velocitySquare,pairing,tilt_time ((ha s hs).1)]
    exact GoodRay.speed ha he hg hs
  have ha : HasDerivAt (fun a => g x (l a)) (g x b) 0 :=
    (g x).hasFDerivAt.comp_hasDerivAt 0 hl
  have hd := (slice_derivative (velocitySquare_diff hm hc)).unique
    ((ha.clm_apply hl).congr_of_eventuallyEq hv)
  have hh := radial_derivative hm hc hp
  rw [hd] at hh
  simpa only [l,zero_smul,add_zero,hg.pos.symm v b,add_self_div_two] using hh

theorem ExpGerm.gauss (he : ExpGerm g x f) (hg : MetricAt g x) (hc : ContDiffAt ℝ 2 f 0) :
    ∀ᶠ v in 𝓝 (0:E), ∀ b : E, g (f v) (fderiv ℝ f v b) (fderiv ℝ f v v) = g x b v := by
  have hr : ∀ᶠ v in 𝓝 (0:E), GoodRay g f v := he.rays hg hc
  filter_upwards [eventually_eventually_nhds.mpr hr] with w hw
  intro b
  have hd := fixed_derivative (fun s hs => tilt_pair hg he hw b hs) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨_,ht,hy,_⟩ := tilt_data hw.self_of_nhds b (right_mem_Icc.mpr zero_le_one)
  have h₀ := (tilt_data hw.self_of_nhds b (left_mem_Icc.mpr zero_le_one)).2.2.1
  rw [radialPair,hy,ht,radialPair,h₀] at hd
  simpa only [tilt,radialV,zero_smul,one_smul,add_zero,map_zero,ContinuousLinearMap.zero_apply,
    sub_zero,one_mul] using hd

end BoundaryArea.LC
