import BoundaryArea.Pairs

/-! # 双点比较的共同结论 -/

noncomputable section
open MeasureTheory Filter Set Matrix
namespace BoundaryArea.Two
open Radial

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {m : ℕ} {t b d L : S × S → ℝ} {a : U → ℝ} {w : ℝ → ℝ} {ω γ δ : ℝ}
    {C : S → Mat m}

def penalty (m : ℕ) (C : S → Mat m) (γ δ : ℝ) (t b : S × S → ℝ) (x : S × S) :=
  γ * ((C x.2).trace - m) + δ * defect m t b x

def PairResult (r : Rays (μ.prod σ) (μ.prod μ) m t b)
    (C : S → Mat m) (a : U → ℝ) (γ δ ω : ℝ) : Prop :=
  Integrable (penalty m C γ δ t b) (μ.prod μ) ∧
  (∫ x, penalty m C γ δ t b x ∂μ.prod μ) ≤ μ.real univ * (ω - μ.real univ) ∧
  μ.real univ ≤ ω ∧
  (μ.real univ = ω → (∀ᵐ x ∂μ.prod μ, t x = b x ∧ t x = b x.swap ∧ C x.2 = 1) ∧
    AllRays r a)

/-- 双点散度场只要求其平均在乘积空间具有光滑化数据。 -/
theorem double (r : Rays (μ.prod σ) (μ.prod μ) m t b)
    (ha : Initial r a) (hw : Normalized σ a m w ω)
    (s : Smoothing (μ.prod μ) m (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hg : 0 < γ) (hd : 0 < δ)
    (hi : Integrable L (μ.prod μ)) (hl : 0 ≤ ∫ x, L x ∂μ.prod μ)
    (point : ∀ᵐ x ∂μ.prod μ,
      1 + avg d x + avg (penalty m C γ δ t b) x + avg L x ≤ avg (kernel m w t b) x) :
    PairResult r C a γ δ ω := by
  let P := penalty m C γ δ t b
  let q := kernel m w t b
  have hcx : ∀ᵐ x ∂μ.prod μ, ConvexForm (C x.2) :=
    Measure.quasiMeasurePreserving_snd.ae hc
  have mp : Measurable P :=
    (measurable_const.mul ((hm.comp measurable_snd).sub measurable_const)).add
      (measurable_const.mul (((r.mt.sub r.mb).pow_const 2).div (r.mt.pow_const m)))
  have mav : Measurable (avg P) :=
    (mp.add (mp.comp measurable_swap)).div measurable_const
  have np : 0 ≤ᵐ[μ.prod μ] P := by
    filter_upwards [hcx, r.regular] with x cx hx
    exact add_nonneg (mul_nonneg hg.le (sub_nonneg.mpr cx.mean))
      (mul_nonneg hd.le (div_nonneg (sq_nonneg _) (pow_pos hx.1 _).le))
  have nav : 0 ≤ᵐ[μ.prod μ] avg P := by
    filter_upwards [np, ae_swap np] with x hx hy
    exact div_nonneg (add_nonneg hx hy) (by norm_num)
  obtain ⟨iq, hq, eq⟩ := angular r ha hw
  obtain ⟨iaq, hia⟩ := average iq
  obtain ⟨ial, hla⟩ := average hi
  have hu : ∀ᵐ x ∂μ.prod μ, 1 + avg d x + avg P x ≤ (avg q - avg L) x := by
    filter_upwards [point] with x hx
    exact le_sub_iff_add_le.mpr hx
  have ht : (∫ x, (avg q - avg L) x ∂μ.prod μ) =
      (∫ x, q x ∂μ.prod μ) - ∫ x, L x ∂μ.prod μ := by
    change (∫ x, avg (kernel m w t b) x - avg L x ∂μ.prod μ) = _
    rw [integral_sub iaq ial, hia, hla]
  have hω : (∫ x, (avg q - avg L) x ∂μ.prod μ) ≤ μ.real univ * ω := by
    rw [ht]
    exact (sub_le_self _ hl).trans hq
  obtain ⟨_, iap, gap, area, he⟩ :=
    balance s (iaq.sub ial) mav.aestronglyMeasurable nav hu hω
  have ip : Integrable P (μ.prod μ) := by
    refine integrable_between (integrable_const (0 : ℝ)) (iap.const_mul 2)
      mp.aestronglyMeasurable np ?_
    filter_upwards [ae_swap np] with x h
    change 0 ≤ P x.swap at h
    change P x ≤ 2 * ((P x + P x.swap)/2)
    linarith
  rw [(average ip).2, area_prod] at gap
  rw [area_prod] at area
  refine ⟨ip, ?_, le_of_mul_le_mul_left area hA, fun h => ?_⟩
  · change (∫ x, P x ∂μ.prod μ) ≤ _
    linarith only [gap]
  obtain ⟨heq, hz, _, _⟩ := he (by rw [area_prod, h])
  rw [ht] at heq
  have hf := eq (le_antisymm hq (heq.ge.trans (sub_le_self _ hl)))
  have hzero : ∀ᵐ x ∂μ.prod μ, t x = b x ∧ C x.2 = 1 := by
    filter_upwards [hz, ae_swap np, hcx, r.regular] with x hx hy cx rx
    change 0 ≤ P x.swap at hy
    change (P x + P x.swap)/2 = 0 at hx
    have hpx : P x ≤ 0 := by linarith only [hx, hy]
    change γ * ((C x.2).trace - m) + δ * defect m t b x ≤ 0 at hpx
    have h₁ := mul_nonneg hg.le (sub_nonneg.mpr cx.mean)
    have h₂ : 0 ≤ δ * defect m t b x :=
      mul_nonneg hd.le (div_nonneg (sq_nonneg _) (pow_pos rx.1 _).le)
    have hb := (mul_eq_zero.mp (show δ * defect m t b x = 0 from
      by linarith only [hpx, h₁, h₂])).resolve_left hd.ne'
    have hC := (mul_eq_zero.mp (show γ * ((C x.2).trace - m) = 0 from
      by linarith only [hpx, h₁, h₂])).resolve_left hg.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hb).resolve_right (pow_pos rx.1 m).ne')), cx.rigid (sub_eq_zero.mp hC)⟩
  refine ⟨?_, all_rays r ha hs (hzero.mono fun _ hx => hx.1) hf⟩
  filter_upwards [hs, hzero, ae_swap hzero] with x hx h₁ h₂
  exact ⟨h₁.1, hx.symm.trans h₂.1, h₁.2⟩

end BoundaryArea.Two
