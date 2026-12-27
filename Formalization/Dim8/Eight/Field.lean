import Eight.Bochner
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Reilly 体项中的导数由二阶光滑性推出。 -/
noncomputable section
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]
    {Γ : E → Symbols E} {X : E → E} {x : E}

def field (Γ : E → Symbols E) (X : E → E) (y : E) :=
  nabla (Γ y) (X y) (fderiv ℝ X y)

def divAt (p : Frame ι E) (Γ : E → Symbols E) (X : E → E) (y : E) :=
  p.tr (field Γ X y)

def current (p : Frame ι E) (Γ : E → Symbols E) (X : E → E) (y : E) :=
  flux p (field Γ X y) (X y)

theorem linear_after {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : F →L[ℝ] W) {f : E → F}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
  L.hasFDerivAt.comp x hf.hasFDerivAt

set_option maxHeartbeats 1400000 in
theorem field_jet (hΓ : DifferentiableAt ℝ Γ x) (hX : ContDiffAt ℝ 2 X x) :
    ∃ B : Symbols E, HasFDerivAt (field Γ X) B x ∧
    ∀ u v, B u v = fderiv ℝ (fderiv ℝ X) x u v +
      fderiv ℝ Γ x u v (X x) + Γ x v (fderiv ℝ X x u) := by
  let L : Symbols E →L[ℝ] Symbols E := (flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := linear_after (F:=Symbols E) (W:=Symbols E) L hΓ
  have hg := hf.clm_apply (hX.differentiableAt (by norm_num)).hasFDerivAt
  have hs : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  refine ⟨_,(hs.differentiableAt le_rfl).hasFDerivAt.add hg,?_⟩
  intro u v
  change fderiv ℝ (fderiv ℝ X) x u v + (Γ x v (fderiv ℝ X x u) + fderiv ℝ Γ x u v (X x)) = _
  abel

theorem current_jet (p : Frame ι E) (hX : DifferentiableAt ℝ X x) {B : Symbols E}
    (hB : HasFDerivAt (field Γ X) B x) :
    ∃ J : E →L[ℝ] E, HasFDerivAt (current p Γ X) J x ∧
      ∀ u, J u = p.tr (B u) • X x + p.tr (field Γ X x) • fderiv ℝ X x u -
      (B u (X x) + field Γ X x (fderiv ℝ X x u)) := by
  have h := (p.tr.hasFDerivAt.comp x hB).fun_smul hX.hasFDerivAt
  refine ⟨_,h.sub (hB.clm_apply hX.hasFDerivAt),?_⟩
  intro u
  simp only [sub_apply,add_apply,comp_apply,smulRight_apply,smul_apply,flip_apply,
    Function.comp_apply]
  abel

theorem reilly (p : Frame ι E) (hΓ : DifferentiableAt ℝ Γ x)
    (hs : ∀ u v, Γ x u v = Γ x v u) (hX : ContDiffAt ℝ 2 X x) :
    divAt p Γ (current p Γ X) x =
      (divAt p Γ X x)^2 - p.tr ((field Γ X x).comp (field Γ X x)) -
      p.tr (radialOp (Γ x) (fderiv ℝ Γ x) (X x)) := by
  obtain ⟨B,hB,hb⟩ := field_jet hΓ hX
  obtain ⟨J,hJ,hj⟩ := current_jet p (hX.differentiableAt (by norm_num)) hB
  change p.tr (nabla (Γ x) (current p Γ X x) (fderiv ℝ (current p Γ X) x)) = _
  rw [hJ.fderiv]
  exact reilly_point p (Γ x) (fderiv ℝ Γ x) (X x) (fderiv ℝ X x)
    (field Γ X x) J (fderiv ℝ (fderiv ℝ X) x) B hs
    (hX.isSymmSndFDerivAt (by simp)) rfl hb hj

theorem reilly_le (p : Frame ι E) (hΓ : DifferentiableAt ℝ Γ x)
    (hs : ∀ u v, Γ x u v = Γ x v u) (hX : ContDiffAt ℝ 2 X x)
    {G : Form E} (hg : Positive G) (q : Frame ι E)
    (hq : ∀ i u, q.a i u = G (q.e i) u)
    (hess : ∀ u v, G u (field Γ X x v) = G (field Γ X x u) v)
    (ric : 0 ≤ q.tr (radialOp (Γ x) (fderiv ℝ Γ x) (X x))) :
    divAt p Γ (current p Γ X) x ≤ (divAt p Γ X x)^2 := by
  rw [reilly p hΓ hs hX,p.invariant q ((field Γ X x).comp (field Γ X x)),
    p.invariant q (radialOp _ _ _)]
  exact (sub_le_self _ ric).trans (sub_le_self _ (q.square_nonneg G hg hq _ hess))

end BoundaryArea.Neumann
end
