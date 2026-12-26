import BoundaryArea.Column

/-! 速度平方的一阶变分给出径向内积的导数。端点只要求连续。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {c : ℝ × ℝ → E} {t a b : ℝ}

def radialPair (g : E → Form E) (c : ℝ × ℝ → E) (s : ℝ) :=
  g (c (0,s)) (partialD varDir c (0,s)) (partialD timeDir c (0,s))

theorem radial_derivative (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 2 c (0,t))
    (hp : nabla g c timeDir (partialD timeDir c) (0,t) = 0) :
    HasDerivAt (radialPair g c) (partialD varDir (velocitySquare g c) (0,t)/2) t := by
  have hv := (partialD_smooth timeDir hc).differentiableAt le_rfl
  have hy := (partialD_smooth varDir hc).differentiableAt le_rfl
  have hd := hc.differentiableAt (by norm_num)
  rw [velocitySquare,first_energy h hd hv,exchange h hc varDir timeDir,add_self_div_two]
  exact parallel_pairing h hd hy hv hp

omit [FiniteDimensional ℝ E] in
theorem velocitySquare_diff (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 2 c (0,t)) :
    DifferentiableAt ℝ (velocitySquare g c) (0,t) := by
  have hv := (partialD_smooth timeDir hc).differentiableAt le_rfl
  exact pairing_diff h (hc.differentiableAt (by norm_num)) hv hv

theorem first_variation_on (d : Radial.Density) (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b))
    (hl : ∀ t ∈ Ioo a b, ∃ (k : E → Form E) (w : ℝ × ℝ → E),
      MetricAt k (w (0,t)) ∧ ContDiffAt ℝ 2 w (0,t) ∧
      nabla k w timeDir (partialD timeDir w) (0,t) = 0 ∧
      F =ᶠ[𝓝 t] radialPair k w ∧
      ∀ᶠ u in 𝓝 (0:ℝ), d.value u t = (1 + velocitySquare k w (u,t))/2) :
    HasDerivAt (d.energy a b) (F b - F a) 0 := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt F (d.first 0 t) t := by
    intro t ht
    obtain ⟨k,w,h,hc,hp,hg,he⟩ := hl t ht
    have hh := ((slice_derivative (velocitySquare_diff h hc)).const_add 1).div_const 2
    rw [(d.d₁ 0 t).unique (hh.congr_of_eventuallyEq he)]
    exact (radial_derivative h hc hp).congr_of_eventuallyEq hg
  have hs : Continuous (d.first 0) := d.c₁.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd
    (hs.intervalIntegrable a b)]
  exact d.diff hab 0

theorem gauss_radial {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (ha : F a = 0)
    (hl : ∀ t ∈ Ioo a b, ∃ (k : E → Form E) (w : ℝ × ℝ → E),
      MetricAt k (w (0,t)) ∧ ContDiffAt ℝ 2 w (0,t) ∧
      nabla k w timeDir (partialD timeDir w) (0,t) = 0 ∧
      F =ᶠ[𝓝 t] radialPair k w ∧
      ∀ᶠ u in 𝓝 (0:ℝ), velocitySquare k w (u,t) = 1) :
    ∀ t ∈ Icc a b, F t = 0 := by
  intro s hs
  have hd : ∀ t ∈ Ioo a s, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨k,w,h,hc,hp,hg,he⟩ := hl t ⟨ht.1,ht.2.trans_le hs.2⟩
    have hz := (slice_derivative (velocitySquare_diff h hc)).unique
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq he)
    have hv := radial_derivative h hc hp
    rw [hz,zero_div] at hv
    exact hv.congr_of_eventuallyEq hg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hF.mono (Icc_subset_Icc_right hs.2)) hd
    (continuous_const (y:=(0:ℝ)) |>.intervalIntegrable a s)
  simpa [ha] using he.symm

end BoundaryArea.LC
