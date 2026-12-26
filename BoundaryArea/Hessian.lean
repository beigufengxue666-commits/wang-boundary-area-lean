import BoundaryArea.Shape

/-! # 将切向 Hessian 的散度公式化成 BoundaryJet。-/
noncomputable section
open Matrix Set
namespace BoundaryArea
open Radial

/-- P、W、N 分别是距离 Hessian 的切向块、混合列和法法元素。
H 是限制到边界后的内蕴 Hessian。两条线性方程为 Hess(r)·grad(r) = 0。 -/
def HessianData {m : ℕ} (C : Mat m) (g : ℝ → ℝ) (t b d : ℝ) : Prop :=
  ∃ (F : Frame m (2*t)) (P H : Mat m) (V W : Fin m → ℝ) (N : ℝ),
    F.RicNonneg ∧ V ⬝ᵥ V + b^2 = 1 ∧
    P.trace + N = (F.shape (2*t)).trace ∧
    P *ᵥ V + b • W = 0 ∧ V ⬝ᵥ W + b*N = 0 ∧
    H = P - b • C ∧
    d = (g t/b)*H.trace + (g t/b^3)*(V ⬝ᵥ (H *ᵥ V)) +
      deriv g t / (2*b)*(V ⬝ᵥ V)

theorem HessianData.jet {m : ℕ} {C : Mat m} {g : ℝ → ℝ} {t b d : ℝ}
    (j : HessianData C g t b d) (hb : 0 < b) : BoundaryJet C g t b d := by
  obtain ⟨F,P,H,V,W,N,hr,hn,ht,hp,hw,rfl,hd⟩ := j
  have hv : V ⬝ᵥ (P *ᵥ V) = b^2*N := by
    have h := congrArg (fun w : Fin m → ℝ => V ⬝ᵥ w) hp
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at h
    linear_combination h - b*hw
  have htr : P.trace = (F.shape (2*t)).trace - N := by linarith only [ht]
  refine ⟨F,V,N,hr,hn,?_⟩
  rw [hd,trace_sub,trace_smul,smul_eq_mul,htr,sub_mulVec,smul_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,hv]
  field_simp
  ring

end BoundaryArea
