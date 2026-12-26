import BoundaryArea.NormalDisk

/-! 真实径向距离的梯度为单位向量，在对数坐标中对应径向单位速度。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E}

namespace NormalDisk
variable (d : NormalDisk g x)

theorem inverse_velocity : ∀ᶠ y in 𝓝 x, ∀ u : E,
    fderiv ℝ d.e.symm y (fderiv ℝ d.e (d.e.symm y) u) = u := by
  filter_upwards [d.inv_limit.eventually (d.smooth.eventually (by simp)),
    d.inverse.eventually (by simp),d.inverse_eq,
    d.inv_limit.eventually (eventually_mem_set.mpr (d.e.open_source.mem_nhds d.source))]
    with y hy hh he hm
  have h : (d.e.symm ∘ d.e) =ᶠ[𝓝 (d.e.symm y)] id := by
    filter_upwards [d.e.open_source.mem_nhds hm] with v hv
    exact d.e.left_inv hv
  have hd := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasFDerivAt d.e.symm (fderiv ℝ d.e.symm y) (d.e (d.e.symm y)) := by rwa [he]
  have ht := (hd'.comp _ (hy.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq h.symm
  intro u
  exact DFunLike.congr_fun (ht.unique (hasFDerivAt_id (𝕜:=ℝ) _)) u

theorem unit_gradient [FiniteDimensional ℝ E] :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ, 0 < t → g x (d.e.symm y) (d.e.symm y) = t^2 →
    ∃ V, g y V V = 1 ∧ HasFDerivAt (softNorm (g x) d.e.symm 0) (g y V) y ∧
      HasFDerivAt d.e.symm (fderiv ℝ d.e.symm y) y ∧
      fderiv ℝ d.e.symm y V = t⁻¹ • d.e.symm y := by
  filter_upwards [d.inv_limit.eventually (d.germ.gauss d.metric d.smooth),d.inverse_eq,
    d.inverse_deriv,d.inverse_velocity,d.inverse.eventually (by simp),d.metric.eventually]
    with y h h₀ hi hv hc hm
  intro t ht he
  let v := d.e.symm y
  let w := fderiv ℝ d.e v v
  have hw := h v
  rw [h₀,he] at hw
  have hf : ContDiffAt ℝ 1 d.e.symm y := hc.of_le (by norm_num)
  have hp : 0 < g x (d.e.symm y) (d.e.symm y) + 0 := by rw [he,add_zero]; positivity
  refine ⟨t⁻¹ • w,?_,?_,(hf.differentiableAt le_rfl).hasFDerivAt,?_⟩
  · rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      show g y w w = t^2 from hw]
    field_simp
  · have hF : ContDiffAt ℝ 1 (softNorm (g x) d.e.symm 0) y :=
      (((g x).contDiff.contDiffAt.comp y hf).clm_apply hf |>.add contDiffAt_const).sqrt hp.ne'
    suffices hs : fderiv ℝ (softNorm (g x) d.e.symm 0) y = g y (t⁻¹ • w) by
      rw [← hs]
      exact (hF.differentiableAt le_rfl).hasFDerivAt
    ext b
    have h₁ := h (fderiv ℝ d.e.symm y b)
    rw [h₀,hi] at h₁
    let l := fun a : ℝ => y + a • b
    have hl : HasDerivAt l b 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add y
    have hy : l 0 = y := by simp [l]
    have hd : HasFDerivAt d.e.symm (fderiv ℝ d.e.symm y) (l 0) := by
      rw [hy]; exact (hf.differentiableAt le_rfl).hasFDerivAt
    have hu := hd.comp_hasDerivAt 0 hl
    have h₂ := ((((g x).hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hu).add_const (0:ℝ)).sqrt
      (by simpa only [Function.comp_apply,hy] using hp.ne')
    have h₃ : HasFDerivAt (softNorm (g x) d.e.symm 0)
        (fderiv ℝ (softNorm (g x) d.e.symm 0) y) (l 0) := by
      rw [hy]; exact (hF.differentiableAt le_rfl).hasFDerivAt
    have hh := (h₃.comp_hasDerivAt 0 hl).unique h₂
    simp only [Function.comp_apply,hy,d.metric.pos.symm (d.e.symm y) (fderiv ℝ d.e.symm y b),
      he,add_zero,Real.sqrt_sq ht.le] at hh
    rw [hh,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),← h₁,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hm.pos.symm w b,div_eq_inv_mul]
  · rw [map_smul]
    exact congrArg (t⁻¹ • ·) (hv v)

end NormalDisk
end BoundaryArea.LC
