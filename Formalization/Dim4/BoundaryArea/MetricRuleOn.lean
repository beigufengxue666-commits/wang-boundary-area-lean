import BoundaryArea.RelativeMetric

/-! 乘积法则的相对导数版本，适用于包含边界的坐标域。 -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open ContinuousLinearMap Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {S : Set E} {X Y : E → E}

theorem symmetric_derivative_on (h : ContDiffWithinAt ℝ 2 g S x)
    (p : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffWithinAt ℝ S x)
    (hx : x ∈ S) : SymmetricD (fderivWithin ℝ g S x) := by
  have hd := (h.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have eval (u v : E) :
      HasFDerivWithinAt (fun t => g t u v)
        (((fderivWithin ℝ g S x).flip u).flip v) S x := by
    simpa using (hd.clm_apply (hasFDerivAt_const u x).hasFDerivWithinAt).clm_apply
      (hasFDerivAt_const v x).hasFDerivWithinAt
  intro z u v
  have he : (fun t => g t u v) =ᶠ[𝓝[S] x] (fun t => g t v u) :=
    p.mono fun _ hp => hp.symm _ _
  have ht := ((eval u v).fderivWithin hu).symm.trans
    (((eval v u).congr_of_eventuallyEq he ((p.self_of_nhdsWithin hx).symm u v)).fderivWithin hu)
  exact congrArg (fun A : E →L[ℝ] ℝ => A z) ht

variable [FiniteDimensional ℝ E]

theorem metric_rule_on (h : ContDiffWithinAt ℝ 2 g S x)
    (p : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffWithinAt ℝ S x)
    (hx : x ∈ S) (a : DifferentiableWithinAt ℝ X S x)
    (b : DifferentiableWithinAt ℝ Y S x) (v : E) :
    fderivWithin ℝ (fun y => g y (X y) (Y y)) S x v =
      g x (fderivWithin ℝ X S x v + gammaOn g S x v (X x)) (Y x) +
      g x (X x) (fderivWithin ℝ Y S x v + gammaOn g S x v (Y x)) := by
  have hd := (h.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have he := ((hd.clm_apply a.hasFDerivWithinAt).clm_apply b.hasFDerivWithinAt).fderivWithin hu
  have ht := compatible (p.self_of_nhdsWithin hx) (symmetric_derivative_on h p hu hx)
    v (X x) (Y x)
  rw [he]
  simp only [add_apply,comp_apply,flip_apply,gammaOn,map_add]
  linarith only [ht]

end BoundaryArea.LC
