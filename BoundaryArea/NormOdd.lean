import BoundaryArea.Law
import BoundaryArea.Odd
import BoundaryArea.Weight8

/-! # 五、七、八维的原函数及归一化 -/
noncomputable section
open Set MeasureTheory
namespace BoundaryArea
namespace Odd
variable {G P Q g : ℝ → ℝ} {z : ℝ}

theorem Five.weight_pos (f : Five G P Q g) (hz : z ∈ Ioc (0 : ℝ) 1) :
    0 < weight 4 G P z := by
  have h0 : 0 ∈ I := ⟨le_rfl,zero_le_one⟩
  have hr := f.toProfile.twice.W_lower h0 (Ioc_subset_Icc_self hz) f.curv
  have h := taylor (weight 4 G P) (wp 4 G P) (wpp 4 G P Q) 0 z
  rw [f.toProfile.zero, zero_mul, add_zero, sub_zero] at h
  have he : weight 4 G P 0 = G 0/2 := by norm_num [weight]; ring
  rw [he] at h
  linarith only [h, f.low 0 h0, pow_le_one₀ hz.1.le hz.2 (n := 2),
    mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

theorem Seven.weight_pos (f : Seven G P Q g) (hz : z ∈ Ioc (0 : ℝ) 1) :
    0 < weight 6 G P z := by
  have h₁ : 1 ∈ I := ⟨zero_le_one,le_rfl⟩
  have h := f.toProfile.twice
  have hh := large_order h f.anti f.toProfile.zero (envelope_drop h.d f.upper)
    (Ioc_subset_Icc_self hz) h₁ hz.2 (by norm_num)
  have he : weight 6 G P 1 = 1-3*G 1 := by norm_num [weight]
  linarith only [he, f.hi, hh]

lemma weight_measurable (m : ℕ) (mG : Measurable G) (mP : Measurable P) :
    Measurable (weight m G P) := by
  unfold weight
  fun_prop

lemma weight_cont {m : ℕ} (f : Profile m G P Q g) :
    ContinuousOn (weight m G P) (Icc 0 1) :=
  fun x hx => (f.twice.d x hx).continuousAt.continuousWithinAt

end Odd

namespace Angle
open Odd
variable {U : Type*} [MeasurableSpace U] {σ : Measure U} [IsFiniteMeasure σ]
    {a : U → ℝ} {G P Q g : ℝ → ℝ}

def primitive4 (G : ℝ → ℝ) (z : ℝ) :=
  (-2/3*z*(4*z^3+8*z^2+6*z+3))*(1-z)^2 +
    8*(1-z^2)^2*z*G z

set_option maxHeartbeats 900000 in
theorem normal5 (s : Cosine σ a ρ4) (f : Five G P Q g)
    (mG : Measurable G) (mP : Measurable P) :
    Two.Normalized σ a 4 (weight 4 G P) (2*σ.real univ) := by
  refine normalize s (weight_measurable _ mG mP) (fun _ hz => f.weight_pos hz)
    (weight_cont f.toProfile) (by unfold ρ4; fun_prop) (primitive4 G) ?_ ?_ ?_
  · have hc : ContinuousOn G (Icc 0 1) :=
      fun x hx => (f.smooth.d x hx).continuousAt.continuousWithinAt
    unfold primitive4
    fun_prop
  · norm_num [primitive4]
  · intro z hz
    have h := hasDerivAt_id' z
    have hp := (((((h.fun_pow 3).const_mul 4).fun_add ((h.fun_pow 2).const_mul 8)).fun_add (h.const_mul 6)).fun_add (hasDerivAt_const z (3 : ℝ)))
    have h₁ := ((h.const_mul (-2/3)).fun_mul hp).fun_mul ((h.const_sub 1).fun_pow 2)
    have h₂ := ((((h.fun_pow 2).const_sub 1).fun_pow 2).const_mul 8).fun_mul h
    refine (h₁.fun_add (h₂.fun_mul (f.smooth.d z (Ioo_subset_Icc_self hz)))).congr_deriv ?_
    norm_num [adjusted, weight, ρ4]
    ring

def primitive6 (G : ℝ → ℝ) (z : ℝ) :=
  (-2/15*z*(48*z^6+144*z^5+168*z^4+120*z^3+80*z^2+45*z+15))*(1-z)^3 +
    32*(1-z^2)^3*z*G z

set_option maxHeartbeats 900000 in
theorem normal7 (s : Cosine σ a ρ6) (f : Seven G P Q g)
    (mG : Measurable G) (mP : Measurable P) :
    Two.Normalized σ a 6 (weight 6 G P) (2*σ.real univ) := by
  refine normalize s (weight_measurable _ mG mP) (fun _ hz => f.weight_pos hz)
    (weight_cont f.toProfile) (by unfold ρ6; fun_prop) (primitive6 G) ?_ ?_ ?_
  · have hc : ContinuousOn G (Icc 0 1) :=
      fun x hx => (f.smooth.d x hx).continuousAt.continuousWithinAt
    unfold primitive6
    fun_prop
  · norm_num [primitive6]
  · intro z hz
    have h := hasDerivAt_id' z
    have hp := ((((((((h.fun_pow 6).const_mul 48).fun_add ((h.fun_pow 5).const_mul 144)).fun_add ((h.fun_pow 4).const_mul 168)).fun_add ((h.fun_pow 3).const_mul 120)).fun_add ((h.fun_pow 2).const_mul 80)).fun_add (h.const_mul 45)).fun_add (hasDerivAt_const z (15 : ℝ)))
    have h₁ := ((h.const_mul (-2/15)).fun_mul hp).fun_mul ((h.const_sub 1).fun_pow 3)
    have h₂ := ((((h.fun_pow 2).const_sub 1).fun_pow 3).const_mul 32).fun_mul h
    refine (h₁.fun_add (h₂.fun_mul (f.smooth.d z (Ioo_subset_Icc_self hz)))).congr_deriv ?_
    norm_num [adjusted, weight, ρ6]
    ring

end Angle
end BoundaryArea
