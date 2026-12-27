import BoundaryArea.Contact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! 从中点差分上界到经典 Hessian 上界。只用一维极小值判别。 -/
noncomputable section
open Filter Topology
namespace BoundaryArea.Weak

theorem scalar_upper {f g : ℝ → ℝ} {a C : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g a 0)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), f t + f (-t) ≤ 2*f 0 + C*t^2) : a ≤ C := by
  let F (t : ℝ) := 2*f 0 + C*t^2 - (f t + f (-t))
  let G (t : ℝ) := C*(2*t) - (g t + g (-t)*(-1))
  have hm : IsLocalMin F 0 := by
    filter_upwards [hc] with t ht
    change F 0 ≤ F t
    unfold F
    rw [neg_zero]
    linarith only [ht]
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have hl := (((hasDerivAt_id' t).pow 2).const_mul C).const_add (2*f 0)
    have hr := (h t).fun_add ((h (-t)).comp t (hasDerivAt_id' t).neg)
    simpa [F,G,Function.comp_def] using hl.fun_sub hr
  have hd' : HasDerivAt G (C*(2*1) - (a + a*(-1)*(-1))) 0 := by
    have hl := ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul C
    have hn : HasDerivAt g a (-(0:ℝ)) := by rwa [neg_zero]
    have hr := hg.fun_add ((hn.comp (0:ℝ) (hasDerivAt_id' _).neg).mul_const (-1))
    exact hl.fun_sub hr
  have hh : deriv F = G := funext fun t => (hd t).deriv
  rw [← hh] at hd'
  have hp := Intrinsic.minimum_second hm
    (Eventually.of_forall (fun t => (hd t).differentiableAt)) hd'
  linarith only [hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {C : ℝ}

theorem second_bound (hf : ContDiff ℝ 2 f) (x v : E)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), f (x + t • v) + f (x - t • v) ≤ 2*f x + C*‖t • v‖^2) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ C*‖v‖^2 := by
  let z := fun t : ℝ => x + t • v
  have hz (t : ℝ) : HasDerivAt z v t := by
    simpa [z] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hd (t : ℝ) : HasDerivAt (fun r => f (z r)) (fderiv ℝ f (z t) v) t :=
    ((hf.differentiable (by norm_num) (z t)).hasFDerivAt).comp_hasDerivAt t (hz t)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg := ((h₂.differentiable le_rfl (z 0)).hasFDerivAt.comp_hasDerivAt 0
    (hz 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  have he : z 0 = x := by simp [z]
  simp only [map_zero,add_zero,Function.comp_apply,he] at hg
  apply scalar_upper hd hg
  filter_upwards [h] with t ht
  simp only [z,zero_smul,add_zero,neg_smul,← sub_eq_add_neg]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at ht
  linarith only [ht]

end BoundaryArea.Weak
