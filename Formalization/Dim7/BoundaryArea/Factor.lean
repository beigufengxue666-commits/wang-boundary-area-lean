import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # C³ 曲线的除零延拓。先在固定区间积分，再对参数求两次导。 -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
namespace BoundaryArea.Radial

def avg01 (F : ℝ → ℝ → ℝ) (s : ℝ) := ∫ t in Ioc (0:ℝ) 1, F s t

theorem diff_avg {F G : ℝ → ℝ → ℝ}
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) (s : ℝ) :
    HasDerivAt (avg01 F) (avg01 G s) s := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn hG.continuousOn
  have h₁ : IntegrableOn (F s) (Ioc 0 1) volume :=
    ((hF s).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h₂ : Continuous (G s) := hG.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C)
    (show (0:ℝ) < 1 from zero_lt_one)
    (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable)) h₁
    h₂.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    exact hC (x,t) ⟨ball_subset_closedBall hx,Ioc_subset_Icc_self ht⟩
  · exact Eventually.of_forall (fun t x _ => hd x t)

def divide (v : ℝ → ℝ) := avg01 (fun s t => v (s*t))
def divideD (a : ℝ → ℝ) := avg01 (fun s t => a (s*t)*t)
def divideDD (b : ℝ → ℝ) := avg01 (fun s t => b (s*t)*t*t)

variable {f v a b : ℝ → ℝ}

theorem divide_zero (v : ℝ → ℝ) : divide v 0 = v 0 := by
  simp [divide,avg01,Real.volume_real_Ioc]

theorem factor (hf : ∀ t, HasDerivAt f (v t) t) (hv : Continuous v) (s : ℝ) :
    f s - f 0 = s * divide v s := by
  have h : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => f (s*t)) (s * v (s*t)) t := by
    intro t _
    have he := (hf (s*t)).comp t ((hasDerivAt_id' t).const_mul s)
    simpa only [mul_one,Function.comp_def,mul_comm] using he
  have h₁ : Continuous (fun t => s * v (s*t)) := by fun_prop
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt h (h₁.intervalIntegrable _ _)
  rw [mul_one,mul_zero,intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at h₂
  exact h₂.symm

theorem divide_deriv (hv : ∀ t, HasDerivAt v (a t) t) (ha : Continuous a) (s : ℝ) :
    HasDerivAt (divide v) (divideD a s) s := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  refine diff_avg (F := fun x t => v (x*t)) (G := fun x t => a (x*t)*t)
    (by intro x; fun_prop) (by fun_prop) ?_ s
  intro x t
  simpa only [one_mul,Function.comp_def] using (hv (x*t)).comp x ((hasDerivAt_id' x).mul_const t)

theorem divideD_deriv (ha : ∀ t, HasDerivAt a (b t) t) (hb : Continuous b) (s : ℝ) :
    HasDerivAt (divideD a) (divideDD b s) s := by
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  refine diff_avg (F := fun x t => a (x*t)*t) (G := fun x t => b (x*t)*t*t)
    (by intro x; fun_prop) (by fun_prop) ?_ s
  intro x t
  simpa only [one_mul,Function.comp_def] using
    ((ha (x*t)).comp x ((hasDerivAt_id' x).mul_const t)).mul_const t

end BoundaryArea.Radial
