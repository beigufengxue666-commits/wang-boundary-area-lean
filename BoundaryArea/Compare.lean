import BoundaryArea.Double

/-! # 将正则点公式和未除分母的弦不等式接入积分比较 -/
noncomputable section
open MeasureTheory Set Filter Matrix
namespace BoundaryArea.Two
open Radial
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {m : ℕ} {t b d L : S × S → ℝ} {a : U → ℝ} {w : ℝ → ℝ} {ω γ δ : ℝ}
    {C : S → Mat m} {g : S × S → ℝ → ℝ}

theorem compare (r : Rays (μ.prod σ) (μ.prod μ) m t b)
    (ha : Initial r a) (hw : Normalized σ a m w ω)
    (s : Smoothing (μ.prod μ) m (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hg : 0 < γ) (hd : 0 < δ)
    (hi : Integrable L (μ.prod μ)) (hl : 0 ≤ ∫ x, L x ∂μ.prod μ)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) (g x) (t x) (b x) (d x))
    (hlo : ∀ᵐ x ∂μ.prod μ, γ ≤ g x (t x))
    (point : ∀ᵐ x ∂μ.prod μ,
      E m (g x) (t x) (b x) + t x ^ m * L x +
      (E m (g x.swap) (t x) (b x.swap) + t x ^ m * L x.swap) +
      δ * ((t x-b x)^2 + (t x-b x.swap)^2) ≤
      b x * w (b x.swap) + b x.swap * w (b x)) :
    PairResult r C a γ δ ω := by
  have hcx : ∀ᵐ x ∂μ.prod μ, ConvexForm (C x.2) :=
    Measure.quasiMeasurePreserving_snd.ae hc
  have hdir : ∀ᵐ x ∂μ.prod μ,
      t x ^ m * (1 + d x + penalty m C γ δ t b x) ≤
        E m (g x) (t x) (b x) + δ * (t x-b x)^2 := by
    filter_upwards [r.regular, hj, hlo, hcx] with x rx jx gx cx
    have h := jx.loss cx rx.1 rx.2.1 (hg.le.trans gx)
    have h' := mul_le_mul_of_nonneg_right gx (sub_nonneg.mpr cx.mean)
    have ht := pow_pos rx.1 m
    have hd' : d x + γ * ((C x.2).trace-m) ≤
        D m (g x (t x)) (deriv (g x) (t x)) (t x) (b x) := by linarith only [h, h']
    have he : t x^m * defect m t b x = (t x-b x)^2 := by
      unfold defect
      exact mul_div_cancel₀ _ ht.ne'
    unfold penalty E
    linarith only [mul_le_mul_of_nonneg_left hd' ht.le, congrArg (fun u : ℝ => δ*u) he]
  apply double r ha hw s hA hc hm hs hg hd hi hl
  filter_upwards [r.regular, hdir, ae_swap hdir, hs, point] with x hx h₁ h₂ h₃ h₄
  rw [h₃] at h₂
  have ht := pow_pos hx.1 m
  apply le_of_mul_le_mul_left _ ht
  have hk : t x^m * avg (kernel m w t b) x =
      (b x * w (b x.swap) + b x.swap * w (b x))/2 := by
    simp only [avg, kernel, h₃, Prod.swap_swap]
    field_simp
  rw [hk]
  unfold avg
  linarith only [h₁, h₂, h₄]

end BoundaryArea.Two
