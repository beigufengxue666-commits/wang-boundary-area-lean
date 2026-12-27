import BoundaryArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# 反向 Fatou 与极点截断
这里没有假定极限场散度可积，先由反向 Fatou 推出可积性。
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BoundaryArea
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- 非负的差 K - fₙ 用 Fatou 控制。只要求 ∫ fₙ 的一个下界趋于 L。 -/
theorem reverse_fatou {K v : S → ℝ} {f : ℕ → S → ℝ} {a : ℕ → ℝ} {L : ℝ}
    (hK : Integrable K μ) (hi : ∀ n, Integrable (f n) μ)
    (hup : ∀ n, f n ≤ᵐ[μ] K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (v x)))
    (ha : ∀ n, a n ≤ ∫ x, f n x ∂μ) (hL : Tendsto a atTop (𝓝 L)) :
    Integrable v μ ∧ L ≤ ∫ x, v x ∂μ := by
  have hv := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) hlim
  let B := ∫ x, K x ∂μ
  let P : ℕ → S → ℝ≥0∞ := fun n x => ENNReal.ofReal (K x - f n x)
  have hp (n : ℕ) : 0 ≤ᵐ[μ] K - f n := by
    filter_upwards [hup n] with x hx
    exact sub_nonneg.mpr hx
  have hP (n : ℕ) : AEMeasurable (P n) μ :=
    (hK.sub (hi n)).aemeasurable.ennreal_ofReal
  have hB : L ≤ B := le_of_tendsto hL <| Eventually.of_forall fun n =>
    (ha n).trans (integral_mono_ae (hi n) hK (hup n))
  have hbound (n : ℕ) : (∫⁻ x, P n x ∂μ) ≤ ENNReal.ofReal (B - a n) := by
    change (∫⁻ x, ENNReal.ofReal ((K - f n) x) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hK.sub (hi n)) (hp n)]
    simp only [Pi.sub_apply, integral_sub hK (hi n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (ha n) _)
  have hvK : 0 ≤ᵐ[μ] K - v := by
    filter_upwards [hlim, ae_all_iff.mpr hup] with x hx hall
    exact sub_nonneg.mpr (le_of_tendsto hx (Eventually.of_forall hall))
  have hl : (∫⁻ x, ENNReal.ofReal ((K - v) x) ∂μ) ≤ ENNReal.ofReal (B - L) := by
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' hP).trans ?_)
    · filter_upwards [hlim] with x hx
      exact (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := K x)).sub hx)).liminf_eq.ge
    · refine liminf_le_of_le (by isBoundedDefault) ?_
      intro c hc
      exact ge_of_tendsto (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := B)).sub hL))
        (hc.mono fun n hn => hn.trans (hbound n))
  have hd : Integrable (K - v) μ :=
    ⟨hK.aestronglyMeasurable.sub hv, (hasFiniteIntegral_iff_ofReal hvK).mpr
      (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)⟩
  have hvi : Integrable v μ := by simpa using hK.sub hd
  rw [← ofReal_integral_eq_lintegral_ofReal hd hvK] at hl
  simp only [Pi.sub_apply, integral_sub hK hvi,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hB)] at hl
  exact ⟨hvi, (sub_le_sub_iff_left B).mp hl⟩

/-- 测度意义下的夹逼，给出两个可积函数之间的可测函数的可积性。 -/
theorem integrable_between {l f u : S → ℝ} (il : Integrable l μ) (iu : Integrable u μ)
    (mf : AEStronglyMeasurable f μ) (lo : l ≤ᵐ[μ] f) (up : f ≤ᵐ[μ] u) : Integrable f μ := by
  refine (iu.norm.add il.norm).mono' mf ?_
  filter_upwards [lo, up] with x h₁ h₂
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (l x), abs_nonneg (u x)],
    by linarith [le_abs_self (u x), abs_nonneg (l x)]⟩

end BoundaryArea
