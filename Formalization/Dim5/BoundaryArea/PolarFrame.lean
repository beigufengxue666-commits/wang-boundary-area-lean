import BoundaryArea.LaunchColumn

/-! 极坐标中的径向和横向正交分解。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {θ : U} {u : Fin m → U} {v : E} {e : Fin m → E}


def projected (u : Fin m → U) (a : U) : Coeff m := fun i => inner ℝ a (u i)

def align (u : Fin m → U) (e : Fin m → E) : U →L[ℝ] E :=
  ∑ i, (innerSL ℝ (u i)).smulRight (e i)

theorem align_axis (ho : Ortho (innerSL ℝ) u) (e : Fin m → E) (j : Fin m) :
    align u e (u j) = e j := by
  unfold Ortho at ho
  simp only [align,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,ho]
  simp

theorem split_frame [FiniteDimensional ℝ U] (hd : Module.finrank ℝ U = m+1)
    (ho : Ortho (innerSL ℝ) (Fin.cons θ u)) (a : U) :
    a = inner ℝ a θ • θ + assemble u (projected u a) := by
  have h := ortho_expand hd ho a
  simp only [assemble,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at h
  exact h

theorem split_pair {G : Form E} (ho : Ortho G (Fin.cons v e))
    (a b : ℝ) (y z : Coeff m) :
    G (a • v + assemble e y) (b • v + assemble e z) = a*b + y ⬝ᵥ z := by
  have ha : (a • v + assemble e y) = assemble (Fin.cons v e) (Fin.cons a y) := by
    simp only [assemble,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have hb : (b • v + assemble e z) = assemble (Fin.cons v e) (Fin.cons b z) := by
    simp only [assemble,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [ha,hb,ortho_pair ho]
  simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem image_sum (L : U →L[ℝ] E) (A : Mat m)
    (h : ∀ j, L (u j) = assemble e (fun i => A i j)) (y : Coeff m) :
    L (assemble u y) = assemble e (A *ᵥ y) := by
  unfold assemble
  rw [map_sum]
  simp only [map_smul,h,assemble,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (y j)]

theorem polar_pair [FiniteDimensional ℝ U] (hd : Module.finrank ℝ U = m+1)
    (ho : Ortho (innerSL ℝ) (Fin.cons θ u)) {G : Form E}
    (hf : Ortho G (Fin.cons v e)) {L : U →L[ℝ] E} {A : Mat m}
    (hr : L θ = v) (ha : ∀ j, L (u j) = assemble e (fun i => A i j)) (a b : U) :
    G (L a) (L b) = inner ℝ a b +
      ((A *ᵥ projected u a) ⬝ᵥ (A *ᵥ projected u b) - projected u a ⬝ᵥ projected u b) := by
  have hh (z : U) : L z = inner ℝ z θ • v + assemble e (A *ᵥ projected u z) := by
    conv => lhs; rw [split_frame hd ho z,map_add,map_smul,hr,image_sum L A ha]
  have hp : inner ℝ a b = inner ℝ a θ * inner ℝ b θ + projected u a ⬝ᵥ projected u b := by
    conv => lhs; rw [split_frame hd ho a,split_frame hd ho b]
    exact split_pair ho _ _ _ _
  rw [hh,hh,split_pair hf,hp]
  ring

end BoundaryArea.LC
