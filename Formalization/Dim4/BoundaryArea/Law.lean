import BoundaryArea.Pairs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 半球余弦的一维积分
若余弦为 z，则边界维数 m 下的角密度正比于 (1-z²)^((m-2)/2)。
先从一元原函数得到比较所需的归一化，常数因子不参与计算。
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace BoundaryArea.Angle
variable {U : Type*} [MeasurableSpace U] {σ : Measure U} [IsFiniteMeasure σ]
    {a : U → ℝ} {w ρ : ℝ → ℝ} {m : ℕ}

/-- 输入是角坐标投影的分布，等式对任意连续测试函数成立。 -/
structure Cosine (σ : Measure U) (a : U → ℝ) (ρ : ℝ → ℝ) : Prop where
  ma : Measurable a
  range : ∀ᵐ u ∂σ, a u ∈ Ioc (0 : ℝ) 1
  law : ∃ c : ℝ, ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∫ u, f (a u) ∂σ) = c * ∫ z in (0 : ℝ)..1, f z * ρ z

def adjusted (m : ℕ) (w : ℝ → ℝ) (z : ℝ) := 2^m*w z - 2

theorem normalize (s : Cosine σ a ρ) (hw : Measurable w)
    (hp : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < w z)
    (hc : ContinuousOn w (Icc 0 1)) (hr : ContinuousOn ρ (Icc 0 1))
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) (he : F 1 = F 0)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F (adjusted m w z * ρ z) z) :
    Two.Normalized σ a m w (2 * σ.real univ) := by
  have ha : ContinuousOn (adjusted m w) (Icc 0 1) :=
    (continuousOn_const.mul hc).sub continuousOn_const
  have hi : Integrable (fun u => 2^m*w (a u)) σ := by
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine (integrable_const ((2:ℝ)^m*K)).mono'
      ((measurable_const.mul (hw.comp s.ma)).aestronglyMeasurable) ?_
    filter_upwards [s.range] with u hu
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)]
    exact mul_le_mul_of_nonneg_left (hK _ (Ioc_subset_Icc_self hu)) (by positivity)
  obtain ⟨c,hc'⟩ := s.law
  have hz := hc' _ ha
  have hcont : ContinuousOn (fun z => adjusted m w z * ρ z) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ha.mul hr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hd
      hcont.intervalIntegrable, he, sub_self, mul_zero] at hz
  unfold adjusted at hz
  rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul] at hz
  refine ⟨hw, ?_, hi, by linarith only [hz]⟩
  filter_upwards [s.range] with u hu
  exact mul_pos (by positivity) (hp _ hu)

def ρ4 (z : ℝ) := 1-z^2
def ρ6 (z : ℝ) := (1-z^2)^2
def ρ7 (z : ℝ) := (1-z^2)^2 * Real.sqrt (1-z^2)

end BoundaryArea.Angle
