import BoundaryArea.Law
import BoundaryArea.Weight8

/-! # 八维的角权归一化 -/
noncomputable section
open Set MeasureTheory
namespace BoundaryArea.Angle
variable {U : Type*} [MeasurableSpace U] {σ : Measure U} [IsFiniteMeasure σ] {a : U → ℝ}

def cap (z : ℝ) := (1-z^2)^3 * Real.sqrt (1-z^2)
def poly7 (z : ℝ) := 6/125*z + 752/1875*z^3 - 32/1875*z^5 - 384/625*z^7

theorem cap_deriv {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt cap (-7*z*ρ7 z) z := by
  have hp : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  have h := ((hasDerivAt_id' z).fun_pow 2).const_sub 1
  refine ((h.fun_pow 3).fun_mul (h.sqrt hp.ne')).congr_deriv ?_
  norm_num [ρ7]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

set_option maxHeartbeats 900000 in
theorem normal8 (s : Cosine σ a ρ7) :
    Two.Normalized σ a 7 Eight.weight (2*σ.real univ) := by
  have hc : Continuous Eight.weight := by unfold Eight.weight Eight.w; fun_prop
  have hp : ∀ z ∈ Ioc (0:ℝ) 1, 0 < Eight.weight z :=
    fun _ hz => div_pos (Eight.w_bounds hz.1 hz.2).1 (by norm_num)
  refine normalize s hc.measurable hp hc.continuousOn (by unfold ρ7; fun_prop)
    (fun z => cap z * poly7 z) ?_ ?_ ?_
  · unfold cap poly7
    fun_prop
  · norm_num [cap,poly7]
  · intro z hz
    have h := hasDerivAt_id' z
    have h₁ := (h.const_mul (6/125)).fun_add ((h.fun_pow 3).const_mul (752/1875))
    have h₂ := (h₁.fun_sub ((h.fun_pow 5).const_mul (32/1875))).fun_sub
      ((h.fun_pow 7).const_mul (384/625))
    refine ((cap_deriv hz).fun_mul h₂).congr_deriv ?_
    norm_num [adjusted, cap, ρ7, Eight.weight, Eight.w]
    ring

end BoundaryArea.Angle
