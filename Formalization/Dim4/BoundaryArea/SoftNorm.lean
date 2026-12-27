import BoundaryArea.ChartMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! 正定双线性型下的柯西不等式和光滑化径向函数的微分。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

variable {G : Form E}

theorem Positive.nonneg (h : Positive G) (z : E) : 0 ≤ G z z := by
  by_cases he : z = 0
  · simp [he]
  exact (h.pos _ he).le

theorem Positive.cs (h : Positive G) (z w : E) :
    (G z w)^2 ≤ G z z * G w w := by
  by_cases he : w = 0
  · simp [he]
  have hp := h.pos w he
  have hn := h.nonneg (G w w • z - G z w • w)
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,h.symm w z] at hn
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hn]

def softNorm (G : Form E) (f : E → E) (ε : ℝ) (z : E) :=
  Real.sqrt (G (f z) (f z) + ε)

theorem soft_norm_diff (h : Positive G) {ε : ℝ} (hp : 0 < ε) (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (softNorm G f ε) x :=
  (((G.contDiff.contDiffAt.comp x hf).clm_apply hf).add contDiffAt_const).sqrt
    (add_pos_of_nonneg_of_pos (h.nonneg _) hp).ne'

theorem soft_norm_deriv (h : Positive G) {ε : ℝ} (hp : 0 < ε) (hf : ContDiffAt ℝ 1 f x) (b : E) :
    fderiv ℝ (softNorm G f ε) x b =
      G (fderiv ℝ f x b) (f x) / Real.sqrt (G (f x) (f x) + ε) := by
  let l := fun a : ℝ => x + a • b
  have hl : HasDerivAt l b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add x
  have h₀ : l 0 = x := by simp [l]
  have hh : HasFDerivAt f (fderiv ℝ f x) (l 0) := by rw [h₀]; exact (hf.differentiableAt le_rfl).hasFDerivAt
  have hv := hh.comp_hasDerivAt 0 hl
  have h₁ := (((G.hasFDerivAt.comp_hasDerivAt 0 hv).clm_apply hv).add_const ε).sqrt
    (add_pos_of_nonneg_of_pos (h.nonneg _) hp).ne'
  have hc := (soft_norm_diff h hp hf).differentiableAt le_rfl
  have h₂ : HasFDerivAt (softNorm G f ε) (fderiv ℝ (softNorm G f ε) x) (l 0) := by
    rw [h₀]; exact hc.hasFDerivAt
  have he := (h₂.comp_hasDerivAt 0 hl).unique h₁
  simp only [Function.comp_apply,h₀,h.symm (f x) (fderiv ℝ f x b)] at he
  rw [he,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end BoundaryArea.LC
