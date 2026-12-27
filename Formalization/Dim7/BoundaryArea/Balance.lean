import BoundaryArea.Weak

/-! # 面积、非负余项和积分取等的共同推理 -/
noncomputable section
open MeasureTheory Set Filter
namespace BoundaryArea

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {q d c : S → ℝ} {m : ℕ} {ω : ℝ}

/-- 既适用于单点，也适用于把两个方向平均之后的乘积空间。
    从点态估计推出全部可积性、面积差和角积分取等。 -/
theorem balance (s : Smoothing μ m d) (hq : Integrable q μ)
    (hc : AEStronglyMeasurable c μ) (hc0 : 0 ≤ᵐ[μ] c)
    (h : ∀ᵐ x ∂μ, 1 + d x + c x ≤ q x) (hω : (∫ x, q x ∂μ) ≤ ω) :
    Integrable d μ ∧ Integrable c μ ∧
    μ.real univ + (∫ x, c x ∂μ) ≤ ω ∧ μ.real univ ≤ ω ∧
    (μ.real univ = ω → (∫ x, q x ∂μ) = ω ∧ c =ᵐ[μ] 0 ∧
      (∫ x, d x ∂μ) = 0 ∧ ∀ᵐ x ∂μ, 1 + d x = q x) := by
  have hd : d ≤ᵐ[μ] q := by
    filter_upwards [h, hc0] with x hx cx
    change 0 ≤ c x at cx
    linarith
  have hupp : d ≤ᵐ[μ] fun x => ‖q x‖ := by
    filter_upwards [hd] with x hx
    exact hx.trans (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge)
  obtain ⟨hi, hv⟩ := s.weak_divergence hq.norm
    (Eventually.of_forall fun _ => norm_nonneg _) hupp
  have hu := (integrable_const (μ := μ) (1 : ℝ)).add hi
  have ic : Integrable c μ := by
    refine integrable_between (integrable_const (0 : ℝ)) (hq.sub hu) hc hc0 ?_
    filter_upwards [h] with x hx
    change c x ≤ q x - (1 + d x)
    linarith
  have hsum : (fun x => 1 + d x + c x) ≤ᵐ[μ] q := h
  have hid : (∫ x, 1 + d x + c x ∂μ) =
      μ.real univ + (∫ x, d x ∂μ) + ∫ x, c x ∂μ := by
    have hu' : Integrable (fun x => 1 + d x) μ := hu
    rw [integral_add hu' ic, integral_add (integrable_const (1 : ℝ)) hi, integral_const,
      smul_eq_mul, mul_one]
  have hle := integral_mono_ae (f := fun x => 1 + d x + c x) (hu.add ic) hq hsum
  rw [hid] at hle
  have hci := integral_nonneg_of_ae hc0
  refine ⟨hi, ic, by linarith, by linarith, fun he => ?_⟩
  have hz : c =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hc0 ic).mp (by linarith)
  have heq := (integral_eq_iff_of_ae_le (f := fun x => 1 + d x + c x) (hu.add ic) hq hsum).mp (by rw [hid]; linarith)
  refine ⟨by linarith, hz, by linarith, ?_⟩
  filter_upwards [hz, heq] with x hx hy
  change 1 + d x + c x = q x at hy
  change c x = 0 at hx
  rwa [hx, add_zero] at hy

end BoundaryArea
