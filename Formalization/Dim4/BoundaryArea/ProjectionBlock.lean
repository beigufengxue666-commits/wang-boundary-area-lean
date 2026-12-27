import BoundaryArea.IndexArea

/-! 两组真实标架的终点投影、初始基变换与 Gram 行列式。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 4 → E} {Z : Fin 3 → E}

theorem resolution (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C) (x y : E) :
    ∑ i, inner ℝ x (C i) * inner ℝ y (C i) = inner ℝ x y := by
  have h : ∑ i, inner ℝ x (C i) • C i = x := by
    apply frame_ext hc hd
    intro j
    rw [sum_inner]
    simp [real_inner_smul_left,orthonormal_iff_ite.mp hc]
  calc
    _ = inner ℝ (∑ i, inner ℝ x (C i) • C i) y := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left,real_inner_comm y]
    _ = _ := by rw [h]

def columns (C : Fin 4 → E) (Z : Fin 3 → E) : Mat 3 :=
  fun i j => inner ℝ (Z j) (C i.succ)

theorem gram (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (i j) :
    ((columns C Z)ᵀ * columns C Z) i j = inner ℝ (Z i) (Z j) := by
  rw [← resolution hd hc, Fin.sum_univ_succ, hz, zero_mul, zero_add]
  rfl

theorem startOrth (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (ho : Orthonormal ℝ Z) :
    (columns C Z)ᵀ * columns C Z = 1 := by
  ext i j
  rw [gram hd hc hz,orthonormal_iff_ite.mp ho,one_apply]

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 4 → E} {Z : Fin 3 → E}

def transverse (B C : Fin 4 → E) : Mat 3 := fun i j => inner ℝ (B i.succ) (C j.succ)

theorem blockOrth (hd : Module.finrank ℝ E = 4) (hb : Orthonormal ℝ B) (hc : Orthonormal ℝ C) :
    let R : Ambient 3 := fromBlocks (fun _ _ => inner ℝ (B 0) (C 0) : Mat 1)
      (fun _ j => inner ℝ (B 0) (C j.succ) : Matrix (Fin 1) (Fin 3) ℝ)
      (fun i _ => inner ℝ (B i.succ) (C 0) : Matrix (Fin 3) (Fin 1) ℝ) (transverse B C)
    R * Rᵀ = 1 := by
  intro R
  let a : Fin 1 ⊕ Fin 3 → Fin 4 := Sum.elim (fun _ => 0) Fin.succ
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) h <;> simp_all [a]
    · exact Subsingleton.elim _ _
    · exact Fin.succ_ne_zero _ h.symm
  have he (i j) : R i j = inner ℝ (B (a i)) (C (a j)) := by
    cases i <;> cases j <;> rfl
  ext i j
  rw [mul_apply, one_apply]
  simp only [transpose_apply,he]
  have hs := resolution hd hc (B (a i)) (B (a j))
  rw [Fin.sum_univ_succ,orthonormal_iff_ite.mp hb] at hs
  simp only [ha.eq_iff] at hs
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  exact hs

theorem project (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (i j) :
    (transverse B C * columns C Z) i j = inner ℝ (Z j) (B i.succ) := by
  rw [real_inner_comm (B i.succ), ← resolution hd hc,Fin.sum_univ_succ,hz,mul_zero,zero_add]
  rfl

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 4 → E} {Z : Fin 3 → E}

theorem abs_det_gram {A D : Mat 3} (h : Aᵀ * A = Dᵀ * D) : |A.det| = |D.det| := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,det_transpose,← sq,← sq] at e
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with hh|hh <;> simp [hh]

theorem oriented {D₀ W : Mat 3} (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0)
    (hG : ∀ i j, inner ℝ (Z i) (Z j) = (D₀ᵀ * D₀) i j) (hw : Wᵀ * W = 1) :
    |(columns C Z * Wᵀ).det| = |D₀.det| := by
  have he : |(columns C Z).det| = |D₀.det| := by
    apply abs_det_gram
    ext i j
    rw [gram hd hc hz, hG]
  have hv := abs_det_gram (A:=W) (D:=1) (by simpa)
  rw [det_one,abs_one] at hv
  rw [det_mul,abs_mul,det_transpose,hv,mul_one,he]

def assemble {J W : Mat 3} {b : ℝ} (hd : Module.finrank ℝ E = 4)
    (hb : Orthonormal ℝ B) (hc : Orthonormal ℝ C) (ha : inner ℝ (B 0) (C 0) = b)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (hw : Wᵀ * W = 1)
    (hj : ∀ i j : Fin 3, inner ℝ (Z j) (B i.succ) = (J * W) i j) :
    EndFrame b J (columns C Z * Wᵀ) where
  V := fun j => inner ℝ (B 0) (C j.succ)
  u := fun i => inner ℝ (B i.succ) (C 0)
  T := transverse B C
  orth := by rw [← ha]; exact blockOrth hd hb hc
  endMap := by
    have hp : transverse B C * columns C Z = J * W := by
      ext i j
      exact (project hd hc hz i j).trans (hj i j)
    rw [← Matrix.mul_assoc, hp,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hw, Matrix.mul_one]

end ExitProjection
end BoundaryArea.LC
end
