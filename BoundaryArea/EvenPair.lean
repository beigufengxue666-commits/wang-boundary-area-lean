import BoundaryArea.Compare

/-! # 四、六维的双端版本。用于把 t=b 同时应用于两个端点。 -/
noncomputable section
open MeasureTheory Filter Set
namespace BoundaryArea
open Radial Two
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t b d : S × S → ℝ} {a : U → ℝ} {ω : ℝ}

lemma constant_normalized (σ : Measure U) [IsFiniteMeasure σ] (a : U → ℝ)
    {m : ℕ} {k : ℝ} (hk : (2:ℝ)^m*k = 2) :
    Normalized σ a m (fun _ => k) (2*σ.real univ) := by
  refine ⟨measurable_const, ?_, integrable_const _, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => by rw [hk]; norm_num
  · rw [integral_const, hk, smul_eq_mul, mul_comm]

theorem paired4 {C : S → Mat 3}
    (r : Rays (μ.prod σ) (μ.prod μ) 3 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 3 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g4 (t x) (b x) (d x)) :
    PairResult r C a (1/2) (1/4) (2*σ.real univ) := by
  refine Two.compare (g := fun _ => g4) (L := fun _ => 0)
    r ha (constant_normalized σ a (k := 1/4) (by norm_num)) s hA hc hm hs
    (by norm_num) (by norm_num) (integrable_const _) (by simp) hj ?_ ?_
  · exact Filter.Eventually.of_forall fun _ => le_rfl
  · filter_upwards [r.regular, ae_swap r.regular] with x hx hy
    have h₁ := (endpoint4 hx.1 hx.2.1 hx.2.2).1
    have h₂ := (endpoint4 hx.1 hy.2.1 hy.2.2).1
    linarith only [h₁,h₂]

theorem paired6 {C : S → Mat 5}
    (r : Rays (μ.prod σ) (μ.prod μ) 5 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 5 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g6 (t x) (b x) (d x)) :
    PairResult r C a (1/4) (1/16) (2*σ.real univ) := by
  refine Two.compare (g := fun _ => g6) (L := fun _ => 0)
    r ha (constant_normalized σ a (k := 1/16) (by norm_num)) s hA hc hm hs
    (by norm_num) (by norm_num) (integrable_const _) (by simp) hj ?_ ?_
  · filter_upwards [r.regular] with x hx
    have ht := hx.1
    unfold g6
    exact le_add_of_nonneg_right (by positivity)
  · filter_upwards [r.regular, ae_swap r.regular] with x hx hy
    have h₁ := (endpoint6 hx.1 hx.2.1 hx.2.2).1
    have h₂ := (endpoint6 hx.1 hy.2.1 hy.2.2).1
    linarith only [h₁,h₂]

end BoundaryArea
