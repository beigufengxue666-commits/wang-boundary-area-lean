import BoundaryArea.Variation
import BoundaryArea.LinearIVP
import BoundaryArea.Shape

/-! # 四维距离场的散度
沿第 i 个切向量只用两个实函数，即平行边界标架下的同向分量及法向分量。
由商法则和端点 Jacobi 场的速度计算散度。 -/
noncomputable section
open Matrix Set Filter
namespace BoundaryArea.Radial
variable {m : ℕ} {L b t d : ℝ} {C : Mat m}

/-- A 是切标架的横向投影，u 是法向的横向投影，V 是终速的切向分量。
Z 的列是端点沿各切向量移动时初始方向的导数。 -/
structure DirectionJet (v : Variation m L) (C : Mat m) (b d : ℝ) where
  A : Mat m
  u : Coeff m
  V : Coeff m
  Z : Mat m
  unit : V ⬝ᵥ V + b^2 = 1
  radial : A *ᵥ V = (-b) • u
  ortho : A * Aᵀ + vecMulVec u u = 1
  endDiff : v.J L * Z = A
  tangent : Fin m → ℝ → ℝ
  normal : Fin m → ℝ → ℝ
  tangZero : ∀ i, tangent i 0 = V i
  normZero : ∀ i, normal i 0 = b
  tangDeriv : ∀ i, HasDerivAt (tangent i) ((Aᵀ * (v.V L * Z) - b • C) i i) 0
  normDeriv : ∀ i, HasDerivAt (normal i)
    (((v.V L * Z)ᵀ *ᵥ u + C *ᵥ V) i) 0
  div : d = ∑ i, deriv (fun r => tangent i r / normal i r / 2) 0

namespace DirectionJet
variable {v : Variation m L}

lemma trace_change (A S : Mat m) (u : Coeff m)
    (h : A * Aᵀ + vecMulVec u u = 1) :
    (Aᵀ * (S * A)).trace = S.trace - (S *ᵥ u) ⬝ᵥ u := by
  rw [trace_mul_comm,Matrix.mul_assoc,eq_sub_of_add_eq h,Matrix.mul_sub,
    Matrix.mul_one,trace_sub,mul_vecMulVec,trace_vecMulVec]

lemma column_change (A S : Mat m) (u V : Coeff m) (h : A *ᵥ V = (-b) • u) :
    V ⬝ᵥ ((S * A)ᵀ *ᵥ u) = -b * ((S *ᵥ u) ⬝ᵥ u) := by
  rw [dotProduct_mulVec,vecMul_transpose,← mulVec_mulVec,h,mulVec_smul,
    smul_dotProduct,smul_eq_mul]

theorem divergence (j : DirectionJet v C b d) (hb : 0 < b) :
    d = (1/2) * ((1/b)*(j.Aᵀ * (v.V L * j.Z) - b • C).trace -
      (1/b^2)*(j.V ⬝ᵥ ((v.V L * j.Z)ᵀ *ᵥ j.u + C *ᵥ j.V))) := by
  refine j.div.trans ?_
  simp only [Matrix.trace,Matrix.diag_apply,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := ((j.tangDeriv i).fun_div (j.normDeriv i)
    ((j.normZero i).trans_ne hb.ne')).div_const (2:ℝ)
  rw [h.deriv,j.tangZero,j.normZero]
  field_simp

theorem jet {f : Variation m (2*t)} (j : DirectionJet f C b d)
    (reg : ∀ s ∈ Ioc 0 (2*t), (f.J s).det ≠ 0)
    (hr : ∀ s ∈ Ioo 0 (2*t), 0 ≤ (f.K s).trace)
    (ht : 0 < t) (hb : 0 < b) : BoundaryJet C g4 t b d := by
  let H := f.frame reg
  let S := H.shape (2*t)
  have h : S * f.J (2*t) = f.V (2*t) := by
    rw [← f.original_jac reg]
    exact (H.shape_action (s:=2*t) ⟨by positivity,le_rfl⟩).trans (f.velocity _).symm
  have he : f.V (2*t) * j.Z = S * j.A := by rw [← h,Matrix.mul_assoc,j.endDiff]
  refine ⟨H,j.V,(S *ᵥ j.u) ⬝ᵥ j.u,hr,j.unit,?_⟩
  refine (j.divergence hb).trans ?_
  rw [he,trace_sub,trace_smul,smul_eq_mul,trace_change _ _ _ j.ortho,
    dotProduct_add,column_change _ _ _ _ j.radial]
  rw [show deriv g4 t = 0 from (hasDerivAt_const t (1/2:ℝ)).deriv]
  unfold g4
  unfold S
  ring

end DirectionJet
end BoundaryArea.Radial
