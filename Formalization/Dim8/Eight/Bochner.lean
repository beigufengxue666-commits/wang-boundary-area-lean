import Eight.Contract
import Mathlib.Tactic.Ring

/-! Reilly 恒等式的内点计算。符号与测地线 Jacobi 算子一致。 -/
noncomputable section
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]

def radialOp (Γ : Symbols E) (dΓ : Three E) (X : E) : E →L[ℝ] E :=
  ((curvatureForm Γ dΓ).flip X).flip X

def nabla (Γ : Symbols E) (X : E) (dX : E →L[ℝ] E) : E →L[ℝ] E :=
  dX + Γ.flip X

theorem nabla_apply (Γ : Symbols E) (X : E) (dX : E →L[ℝ] E) (u : E) :
    nabla Γ X dX u = dX u + Γ u X := rfl

def flux (p : Frame ι E) (S : E →L[ℝ] E) (X : E) := p.tr S • X - S X

theorem commute_field (Γ : Symbols E) (dΓ : Three E) (X : E)
    (dX : E →L[ℝ] E) (ddX B : Symbols E)
    (hd : ∀ u v, ddX u v = ddX v u)
    (hB : ∀ u v, B u v = ddX u v + dΓ u v X + Γ v (dX u))
    (u v : E) :
    B u v + Γ u (nabla Γ X dX v) - (B v u + Γ v (nabla Γ X dX u)) =
      curvatureForm Γ dΓ u v X := by
  rw [hB,hB,hd u v,nabla_apply,nabla_apply,map_add,map_add,curvature_eq]
  abel

set_option maxHeartbeats 1500000 in
theorem reilly_point (p : Frame ι E) (Γ : Symbols E) (dΓ : Three E)
    (X : E) (dX S dJ : E →L[ℝ] E) (ddX B : Symbols E)
    (hΓ : ∀ u v, Γ u v = Γ v u) (hd : ∀ u v, ddX u v = ddX v u)
    (hS : S = nabla Γ X dX)
    (hB : ∀ u v, B u v = ddX u v + dΓ u v X + Γ v (dX u))
    (hJ : ∀ u, dJ u = p.tr (B u) • X + p.tr S • dX u - (B u X + S (dX u))) :
    p.tr (nabla Γ (flux p S X) dJ) =
      (p.tr S)^2 - p.tr (S.comp S) - p.tr (radialOp Γ dΓ X) := by
  have he : nabla Γ (flux p S X) dJ =
      (p.tr.comp B).smulRight X + (p.tr S) • S -
      ((B X + (Γ X).comp S + radialOp Γ dΓ X) + S.comp S - S.comp (Γ X)) := by
    ext u
    have hR : radialOp Γ dΓ X u =
        (B u X + Γ u (S X)) - (B X u + Γ X (S u)) := by
      rw [hS]
      exact (commute_field Γ dΓ X dX ddX B hd hB u X).symm
    simp only [nabla_apply,flux,hJ,map_sub,map_smul,add_apply,sub_apply,
      smulRight_apply,smul_apply,comp_apply,hR]
    have hu : S u = dX u + Γ X u := by rw [hS,nabla_apply,hΓ u X]
    rw [hu,hΓ u X,map_add S,smul_add]
    abel
  rw [he,map_sub,map_add,p.rank_one,comp_apply,map_smul,smul_eq_mul,map_sub,
    map_add,map_add,map_add,p.cyclic p S (Γ X)]
  ring

end BoundaryArea.Neumann
end
