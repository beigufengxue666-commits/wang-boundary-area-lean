import BoundaryArea.PathUniform

/-! 从零起积分是连续曲线空间上的有界线性算子。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E : Type*} [NormedAddCommGroup E]

open MeasureTheory

def extend (v : Arc E) : ℝ → E := IccExtend zero_le_one v

theorem extend_cont (v : Arc E) : Continuous (extend v) :=
  continuous_IccExtend_iff.mpr v.continuous

theorem extend_mem (v : Arc E) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    extend v s = v ⟨s,hs⟩ := IccExtend_of_mem zero_le_one v hs

variable [NormedSpace ℝ E] [CompleteSpace E]

def primitive (v : Arc E) : Arc E :=
  ⟨fun s => ∫ r in (0:ℝ)..(s:ℝ), extend v r,
    (intervalIntegral.differentiable_integral_of_continuous
      (a:=0) (extend_cont v)).continuous.comp continuous_subtype_val⟩

def integrate : Arc E →L[ℝ] Arc E :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := by
        intro v w
        ext s
        exact intervalIntegral.integral_add
          ((extend_cont v).intervalIntegrable 0 (s:ℝ)) ((extend_cont w).intervalIntegrable _ _)
      map_smul' := by
        intro c v
        ext s
        exact intervalIntegral.integral_smul c (extend v) }
    1 (by
      intro v
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
      intro s
      have hb : ∀ r ∈ uIoc (0:ℝ) (s:ℝ), ‖extend v r‖ ≤ ‖v‖ :=
        fun r _ => v.norm_coe_le_norm (projIcc 0 1 zero_le_one r)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
        (mul_le_of_le_one_right (norm_nonneg _) (by
          rw [sub_zero,abs_of_nonneg s.property.1]; exact s.property.2)))

theorem integrate_eq (v : Arc E) (s : Time) :
    integrate v s = ∫ r in (0:ℝ)..(s:ℝ), extend v r := rfl

end BoundaryArea.LC.IVP
