import BoundaryArea.Matrices
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Jacobi 方程的唯一性。将位置和速度合并成一次方程，在闭区间上用 Grönwall。 -/
noncomputable section
open Matrix Set
open scoped NNReal
namespace BoundaryArea.Radial
variable {m : ℕ} {s : ℝ}
abbrev Coeff (m : ℕ) := Fin m → ℝ
abbrev State (m : ℕ) := Coeff m × Coeff m

def system (K : Mat m) : State m →L[ℝ] State m :=
  LinearMap.toContinuousLinearMap
    (LinearMap.prod (LinearMap.snd ℝ (Coeff m) (Coeff m))
      ((-K.mulVecLin).comp (LinearMap.fst ℝ (Coeff m) (Coeff m))))

lemma system_apply (K : Mat m) (y : State m) :
    system K y = (y.2, -(K *ᵥ y.1)) := rfl

theorem system_cont {K : ℝ → Mat m} (hk : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 s)) :
    ContinuousOn (fun t => system (K t)) (Icc 0 s) := by
  apply continuousOn_clm_apply.mpr
  intro y
  simp only [system_apply]
  apply continuousOn_const.prodMk
  apply ContinuousOn.neg
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun t => ∑ j, K t i j * y.1 j) _
  exact continuousOn_finset_sum Finset.univ fun j _ => (hk i j).mul continuousOn_const

theorem zero_state {K : ℝ → Mat m} {f : ℝ → State m} (hs : 0 ≤ s)
    (hk : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 s))
    (h : ∀ t ∈ Icc 0 s, HasDerivAt f (system (K t) (f t)) t) (he : f s = 0) :
    f 0 = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (system_cont hk)
  let R : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr hs))⟩
  have hv : ∀ t ∈ Ioc 0 s, LipschitzOnWith R (system (K t)) univ := by
    intro t ht
    have hb : ‖system (K t)‖ ≤ (R : ℝ) := hC t (Ioc_subset_Icc_self ht)
    exact (ContinuousLinearMap.opNorm_le_iff_lipschitz.mp hb).lipschitzOnWith
  have hh : EqOn f (fun _ => 0) (Icc 0 s) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun t => system (K t)) (s := fun _ => univ)
      hv (fun u hu => (h u hu).continuousAt.continuousWithinAt)
      (fun u hu => (h u (Ioc_subset_Icc_self hu)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const ?_ (fun _ _ => mem_univ _) he
    intro t _
    change HasDerivWithinAt _ (system (K t) 0) _ _
    rw [map_zero]
    exact (hasDerivAt_const t (0 : State m)).hasDerivWithinAt
  exact hh (left_mem_Icc.mpr hs)

theorem MD.action {A : ℝ → Mat m} {a : Mat m} (h : MD A a s) (u : Coeff m) :
    HasDerivAt (fun t => A t *ᵥ u) (a *ᵥ u) s := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun t => ∑ j, A t i j * u j) (∑ j, a i j * u j) s
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h i j).mul_const (u j)

end BoundaryArea.Radial
