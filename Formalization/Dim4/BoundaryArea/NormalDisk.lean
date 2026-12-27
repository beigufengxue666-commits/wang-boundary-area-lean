import BoundaryArea.NormalGauss
import BoundaryArea.SoftNorm

/-! 正规坐标逆映射及其光滑化径向函数的梯度界。在零点同样有效。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

structure NormalDisk (g : E → Form E) (x : E) where
  e : OpenPartialHomeomorph E E
  source : (0:E) ∈ e.source
  germ : ExpGerm g x e
  smooth : ContDiffAt ℝ 2 e 0
  inverse : ContDiffAt ℝ 2 e.symm x
  metric : MetricAt g x

variable [FiniteDimensional ℝ E]

theorem normal_disk (hg : MetricAt g x) (hs : ContDiffAt ℝ 3 g x) :
    Nonempty (NormalDisk g x) := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨f,hf,hc,hd⟩ := hg.exponential (n:=2) (by decide) (by norm_num; exact hs)
  have hd' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hd.hasFDerivAt
  have hc' : ContDiffAt ℝ 2 f 0 := by simpa using hc
  have hn : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let e := hc'.toOpenPartialHomeomorph f hd' hn
  refine ⟨⟨e,hc'.mem_toOpenPartialHomeomorph_source hd' hn,hf,hc',?_,hg⟩⟩
  have hi : ContDiffAt ℝ 2 e.symm (f 0) := hc'.to_localInverse hd' hn
  rwa [hf.origin] at hi

namespace NormalDisk
variable (d : NormalDisk g x)

omit [FiniteDimensional ℝ E] in
theorem center : d.e.symm x = 0 :=
  (congrArg d.e.symm d.germ.origin.symm).trans (d.e.left_inv d.source)

omit [FiniteDimensional ℝ E] in
theorem inv_limit : Tendsto d.e.symm (𝓝 x) (𝓝 0) := by
  simpa only [d.center] using d.inverse.continuousAt.tendsto

omit [FiniteDimensional ℝ E] in
theorem inverse_eq : ∀ᶠ y in 𝓝 x, d.e (d.e.symm y) = y := by
  have h : x ∈ d.e.target := by
    have hh := d.e.map_source d.source
    rw [d.germ.origin] at hh
    exact hh
  filter_upwards [d.e.open_target.mem_nhds h] with y hy
  exact d.e.right_inv hy

omit [FiniteDimensional ℝ E] in
theorem inverse_deriv : ∀ᶠ y in 𝓝 x, ∀ u : E,
    fderiv ℝ d.e (d.e.symm y) (fderiv ℝ d.e.symm y u) = u := by
  filter_upwards [d.inv_limit.eventually (d.smooth.eventually (by simp)),
    d.inverse.eventually (by simp),eventually_eventually_nhds.mpr d.inverse_eq] with y hy hh he
  have h : (d.e ∘ d.e.symm) =ᶠ[𝓝 y] id := he
  have ht := ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hh.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq h.symm
  intro u
  exact DFunLike.congr_fun (ht.unique (hasFDerivAt_id (𝕜:=ℝ) y)) u

theorem gradient : ∀ᶠ y in 𝓝 x, ∀ ε : ℝ, 0 < ε →
    ContDiffAt ℝ 1 (softNorm (g x) d.e.symm ε) y ∧ ∀ b : E,
    (fderiv ℝ (softNorm (g x) d.e.symm ε) y b)^2 ≤ g y b b := by
  filter_upwards [d.inv_limit.eventually (d.germ.gauss d.metric d.smooth),d.inverse_eq,
    d.inverse_deriv,d.inverse.eventually (by simp),d.metric.eventually] with y h h₀ hi hc hm
  intro ε hp
  have hf : ContDiffAt ℝ 1 d.e.symm y := hc.of_le (by norm_num)
  refine ⟨soft_norm_diff d.metric.pos hp hf,?_⟩
  intro b
  have h₁ := h (fderiv ℝ d.e.symm y b)
  have h₂ := h (d.e.symm y)
  rw [h₀,hi] at h₁
  rw [h₀] at h₂
  have hd := add_pos_of_nonneg_of_pos (d.metric.pos.nonneg (d.e.symm y)) hp
  rw [soft_norm_deriv d.metric.pos hp hf,div_pow,Real.sq_sqrt hd.le,div_le_iff₀ hd,← h₁]
  apply (hm.pos.cs b _).trans
  rw [h₂]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) (hm.pos.nonneg b)

end NormalDisk
end BoundaryArea.LC
