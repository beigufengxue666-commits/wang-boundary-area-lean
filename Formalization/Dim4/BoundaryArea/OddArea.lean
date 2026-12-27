import BoundaryArea.Compare
import BoundaryArea.Odd

/-! # 五维与七维的面积和取等比较 -/
noncomputable section
open MeasureTheory Filter Set
namespace BoundaryArea
open Radial Two Odd
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t b d : S × S → ℝ} {a : U → ℝ} {ω : ℝ} {G P Q g : ℝ → ℝ}

theorem comparison5 {C : S → Mat 4} (f : Five G P Q g)
    (r : Rays (μ.prod σ) (μ.prod μ) 4 t b)
    (ha : Initial r a) (hw : Normalized σ a 4 (weight 4 G P) ω)
    (s : Smoothing (μ.prod μ) 4 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g (t x) (b x) (d x)) :
    PairResult r C a (21/100) (9/725) ω := by
  refine Two.compare (g := fun _ => g) (L := fun _ => 0)
    r ha hw s hA hc hm hs (by norm_num) (by norm_num)
    (integrable_const _) (by simp) hj ?_ ?_
  · filter_upwards [r.regular] with x hx
    exact f.lower hx.1
  · filter_upwards [r.regular, ae_swap r.regular] with x hx hy
    simp only [mul_zero, add_zero]
    have h := f.pair (a := b x) (b := b x.swap) hx.1 hx.2 hy.2
    linarith only [h]

theorem comparison7 {C : S → Mat 6} (f : Seven G P Q g)
    (r : Rays (μ.prod σ) (μ.prod μ) 6 t b)
    (ha : Initial r a) (hw : Normalized σ a 6 (weight 6 G P) ω)
    (s : Smoothing (μ.prod μ) 6 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g (t x) (b x) (d x)) :
    PairResult r C a (616/10000) (7/10175) ω := by
  refine Two.compare (g := fun _ => g) (L := fun _ => 0)
    r ha hw s hA hc hm hs (by norm_num) (by norm_num)
    (integrable_const _) (by simp) hj ?_ ?_
  · filter_upwards [r.regular] with x hx
    exact f.lower hx.1
  · filter_upwards [r.regular, ae_swap r.regular] with x hx hy
    simp only [mul_zero, add_zero]
    have h := f.pair (a := b x) (b := b x.swap) hx.1 hx.2 hy.2
    linarith only [h]

end BoundaryArea
