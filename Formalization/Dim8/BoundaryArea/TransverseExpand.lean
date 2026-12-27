import BoundaryArea.Components

/-! 满维正交标架中，通过内积恢复横向分量。 -/
noncomputable section
set_option maxHeartbeats 1200000
open Matrix Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {G : Form E} {v : E} {e : Fin m → E}

theorem ortho_expand (hd : Module.finrank ℝ E = m) (ho : Ortho G e) (Y : E) :
    Y = assemble e (fun i => G Y (e i)) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] E :=
    { toFun := assemble e
      map_add' := by intro a b; simp [assemble,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro r a; simp [assemble,MulAction.mul_smul,Finset.smul_sum] }
  have hi : Function.Injective L := by
    intro a b h
    change assemble e a = assemble e b at h
    funext i
    rw [← ortho_coordinate ho a i,h,ortho_coordinate ho b i]
  have he : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ E := by simp [hd]
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi Y
  change assemble e a = Y at ha
  rw [← ha]
  simp only [ortho_coordinate ho]

theorem transverse_expand (hd : Module.finrank ℝ E = m+1)
    (ho : Ortho G (Fin.cons v e)) {Y : E} (hy : G Y v = 0) :
    Y = assemble e (fun i => G Y (e i)) := by
  have he := ortho_expand hd ho Y
  simp only [assemble,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hy,zero_smul,zero_add] at he
  exact he

omit [FiniteDimensional ℝ E] in
theorem transverse_ortho (ho : Ortho G (Fin.cons v e)) : Ortho G e := by
  intro i j
  simpa only [Fin.cons_succ,Fin.succ_inj] using ho i.succ j.succ

end BoundaryArea.LC
