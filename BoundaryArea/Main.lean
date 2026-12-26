import BoundaryArea.Rigidity
import BoundaryArea.EvenPair
import BoundaryArea.OddArea
import BoundaryArea.EightArea
import BoundaryArea.Latitude
import BoundaryArea.NormOdd
import BoundaryArea.NormEight
import BoundaryArea.Single

/-!
# 统一入口，k = 1

下列五个定理是条件性面积及等号刚性定理。每个维数使用其实际的欧氏模型维数。
假设中仍有射线换元、微分方程、散度光滑化和几何对应数据；这些不能从定理名省略。
-/
noncomputable section
open MeasureTheory Filter Set
namespace BoundaryArea.Main
open Radial Two Rigidity Angle

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {S U Y : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t b d : S × S → ℝ} {a : U → ℝ} {O : Set Y} {G P Q g : ℝ → ℝ}

theorem area4 {C : S → Mat 3} {c : Rn 4}
    (r : Rays (μ.prod σ) (μ.prod μ) 3 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 3 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g4 (t x) (b x) (d x))
    (areas : Areas μ 3 O c (2*σ.real univ))
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 4) Y) (dir : U → Rn 4),
      fan.O = O ∧ fan.c = c ∧ Corresponds fan r p a dir) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ ↔ Round O c) := by
  have h := paired4 r ha s hA hc hm hs hj
  exact pair_rigidity hA h areas links

theorem area5 {C : S → Mat 4} {c : Rn 5}
    (r : Rays (μ.prod σ) (μ.prod μ) 4 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 4 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (law : Cosine σ a ρ4)
    (f : Odd.Five G P Q g) (mG : Measurable G) (mP : Measurable P)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g (t x) (b x) (d x))
    (areas : Areas μ 4 O c (2*σ.real univ))
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 5) Y) (dir : U → Rn 5),
      fan.O = O ∧ fan.c = c ∧ Corresponds fan r p a dir) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ ↔ Round O c) := by
  have h := comparison5 f r ha (normal5 law f mG mP) s hA hc hm hs hj
  exact pair_rigidity hA h areas links

theorem area6 {C : S → Mat 5} {c : Rn 6}
    (r : Rays (μ.prod σ) (μ.prod μ) 5 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 5 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g6 (t x) (b x) (d x))
    (areas : Areas μ 5 O c (2*σ.real univ))
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 6) Y) (dir : U → Rn 6),
      fan.O = O ∧ fan.c = c ∧ Corresponds fan r p a dir) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ ↔ Round O c) := by
  have h := paired6 r ha s hA hc hm hs hj
  exact pair_rigidity hA h areas links

theorem area7 {C : S → Mat 6} {c : Rn 7}
    (r : Rays (μ.prod σ) (μ.prod μ) 6 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 6 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (law : Cosine σ a ρ6)
    (f : Odd.Seven G P Q g) (mG : Measurable G) (mP : Measurable P)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) g (t x) (b x) (d x))
    (areas : Areas μ 6 O c (2*σ.real univ))
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 7) Y) (dir : U → Rn 7),
      fan.O = O ∧ fan.c = c ∧ Corresponds fan r p a dir) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ ↔ Round O c) := by
  have h := comparison7 f r ha (normal7 law f mG mP) s hA hc hm hs hj
  exact pair_rigidity hA h areas links

theorem area8 {C : S → Mat 7} {c : Rn 8} {M : Type*} [MeasurableSpace M] {ν : Measure M}
    (r : Rays (μ.prod σ) (μ.prod μ) 7 t b)
    (ha : Initial r a) (s : Smoothing (μ.prod μ) 7 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (law : Cosine σ a ρ7)
    (mean : S → ℝ)
    (hR : ReillyData ν (μ.prod μ) (fun x => C x.2) (centered t mean) (spectral t b mean))
    (hi : Integrable (spectral t b mean) (μ.prod μ))
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) (Eight.g (mean x.1)) (t x) (b x) (d x))
    (areas : Areas μ 7 O c (2*σ.real univ))
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 8) Y) (dir : U → Rn 8),
      fan.O = O ∧ fan.c = c ∧ Corresponds fan r p a dir) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ ↔ Round O c) := by
  have h := comparison8 mean r ha (normal8 law) s hA hc hm hs hj hR hi
  exact pair_rigidity hA h areas links

end BoundaryArea.Main
