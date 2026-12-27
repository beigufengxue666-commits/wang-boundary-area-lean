import BoundaryArea.Fatou

/-!
# 两次极限与极点截断
输入为光滑逼近场的积分恒等式以及局部估计，不要求原场满足积分不等式。
n 控制截断半径，j 控制光滑化尺度。两种极限按此处所示次序处理。
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace BoundaryArea
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {d : S → ℝ}

/-- d 表示正则集上的散度，U 为截断函数乘光滑散度，flux 为光滑场与截断梯度的内积。
    在环带上 δ/δ^m 恰为 δ^{-1} δ^{2-m}。 -/
structure Smoothing (μ : Measure S) (m : ℕ) (d : S → ℝ) where
  δ : ℕ → ℝ
  cut : ℕ → S → ℝ
  ann : ℕ → Set S
  U : ℕ → ℕ → S → ℝ
  flux : ℕ → ℕ → S → ℝ
  K : ℕ → S → ℝ
  C : ℝ
  B : ℝ
  pos : ∀ n, 0 < δ n
  shrink : Tendsto δ atTop (𝓝 0)
  cut_unit : ∀ n, ∀ᵐ x ∂μ, cut n x ∈ Icc (0 : ℝ) 1
  exhaust : ∀ᵐ x ∂μ, Tendsto (fun n => cut n x) atTop (𝓝 1)
  nonneg : 0 ≤ C
  volume : ∀ n, μ.real (ann n) ≤ B * δ n ^ m
  measurable : ∀ n, MeasurableSet (ann n)
  smooth_int : ∀ n j, Integrable (U n j) μ
  flux_int : ∀ n j, Integrable (flux n j) μ
  stokes : ∀ n j, (∫ x, U n j x + flux n j x ∂μ) = 0
  flux_bound : ∀ n j, ∀ᵐ x ∂μ, |flux n j x| ≤
    (ann n).indicator (fun _ => C * δ n / δ n ^ m) x
  major_int : ∀ n, Integrable (K n) μ
  smooth_bound : ∀ n j, U n j ≤ᵐ[μ] K n
  regular : ∀ n, ∀ᵐ x ∂μ, Tendsto (fun j => U n j x) atTop (𝓝 (cut n x * d x))

namespace Smoothing
variable [IsFiniteMeasure μ] {m : ℕ} (s : Smoothing μ m d)
theorem flux_le (n j : ℕ) :
    (∫ x, s.flux n j x ∂μ) ≤ s.B * s.C * s.δ n := by
  let c := s.C * s.δ n / s.δ n ^ m
  have hδ := s.pos n
  have hc : 0 ≤ c := div_nonneg (mul_nonneg s.nonneg hδ.le) (pow_pos hδ _).le
  have hi := (integrable_const (μ := μ) c).indicator (s.measurable n)
  calc
    _ ≤ ∫ x, (s.ann n).indicator (fun _ => c) x ∂μ := by
      apply integral_mono_ae (s.flux_int n j) hi
      filter_upwards [s.flux_bound n j] with x h
      exact (le_abs_self _).trans h
    _ = μ.real (s.ann n) * c := by
      rw [integral_indicator (s.measurable n), setIntegral_const, smul_eq_mul]
    _ ≤ s.B * s.δ n ^ m * c := mul_le_mul_of_nonneg_right (s.volume n) hc
    _ = _ := by unfold c; field_simp

theorem cut_integral (n : ℕ) :
    Integrable (fun x => s.cut n x * d x) μ ∧
    -(s.B * s.C * s.δ n) ≤ ∫ x, s.cut n x * d x ∂μ := by
  refine reverse_fatou (s.major_int n) (s.smooth_int n) (s.smooth_bound n)
    (s.regular n) (a := fun _ => -(s.B * s.C * s.δ n)) ?_ tendsto_const_nhds
  intro j
  have h := s.stokes n j
  rw [integral_add (s.smooth_int n j) (s.flux_int n j)] at h
  linarith only [h, s.flux_le n j]

include s in
/-- 只需要一个非负可积上界。单点比较可直接用极坐标核作上界。 -/
theorem weak_divergence {Q : S → ℝ} (hi : Integrable Q μ)
    (hn : 0 ≤ᵐ[μ] Q) (h : d ≤ᵐ[μ] Q) :
    Integrable d μ ∧ 0 ≤ ∫ x, d x ∂μ := by
  have hl : Tendsto (fun n => -(s.B * s.C * s.δ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using (s.shrink.const_mul (s.B * s.C)).neg
  refine reverse_fatou hi (fun n => (s.cut_integral n).1) ?_ ?_
    (fun n => (s.cut_integral n).2) hl
  · intro n
    filter_upwards [s.cut_unit n, hn, h] with x hc hq hd
    exact (mul_le_mul_of_nonneg_left hd hc.1).trans (mul_le_of_le_one_left hq hc.2)
  · filter_upwards [s.exhaust] with x hx
    simpa only [one_mul] using hx.mul_const (d x)

end Smoothing
end BoundaryArea
