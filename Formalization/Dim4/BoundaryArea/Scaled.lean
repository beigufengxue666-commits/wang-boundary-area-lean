import BoundaryArea.Main
import BoundaryArea.Support
import BoundaryArea.Scale
import BoundaryArea.ExitAtlas
import BoundaryArea.Mean
import BoundaryArea.Hessian

/-!
# 四到八维的原尺度结论
每条结论依赖若干明确的几何输入。仅凭 Ric 和第二基本形式的流形定理仍待构造。
Ω 为原空间 Z 的内部，Y 是按 k 放大的度量空间，i 把边界点送入 Y。
q 为 Hausdorff 测度的公共归一化常数。
-/
noncomputable section
open MeasureTheory Filter Set
namespace BoundaryArea.Scaled
open Radial Two Rigidity Angle Main

variable {S U Y Z E ι : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν₀ : Measure E} [ν₀.IsAddHaarMeasure]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t b d : S × S → ℝ} {a : U → ℝ} {Ω : Set Z} {G P Q g : ℝ → ℝ}
    {k q : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure μ] in
theorem chord_swap (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2) :
    ∀ᵐ x ∂μ.prod μ, t x.swap = t x := by
  refine Eventually.of_forall fun x => ?_
  rw [ht, ht x]
  exact congrArg (fun z : ℝ => z/2) (dist_comm (i x.2) (i x.1))

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace S] in
theorem chord_bound [CompactSpace Y] (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2) :
    ∀ x, |t x| ≤ Metric.diam (univ : Set Y) / 2 := by
  intro x
  rw [ht,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ _) (mem_univ _)) (by norm_num)

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem jets {m : ℕ} {C : S → Mat m} {w : S → ℝ → ℝ}
    (r : Rays (μ.prod σ) (μ.prod μ) m t b)
    (j : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) (w x.1) (t x) (b x) (d x)) :
    ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) (w x.1) (t x) (b x) (d x) := by
  filter_upwards [j,r.regular] with x h h'
  exact h.jet h'.2.1

theorem area4 {C : S → Mat 3} {c : Rn 4}
    (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (exit : Atlas.ExitAtlas ν₀ ι (μ.prod σ) (μ.prod μ) 3 t b)
    (ha : Initial exit.rays a) (s : Smoothing (μ.prod μ) 3 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2)
    (hj : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) g4 (t x) (b x) (d x))
    (hq : 0 < q) (hμ : μ.real univ = q*(μH[(3:ℝ)] (e '' Ω)ᶜ).toReal)
    (hω : 2*σ.real univ = q*(μH[(3:ℝ)] (Metric.sphere c 1)).toReal)
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 4) Y) (dir : U → Rn 4),
      fan.O = e '' Ω ∧ fan.c = c ∧ Corresponds fan exit.rays p a dir) :
    let A := q*(μH[(3:ℝ)] Ωᶜ).toReal
    let ω := q*(μH[(3:ℝ)] (Metric.sphere c 1)).toReal
    k^3*A ≤ ω ∧ (k^3*A = ω ↔ RoundAt Ω (0:Rn 4) (1/k)) := by
  have H := Main.area4 (O := e '' Ω) (c := c) exit.rays ha s hA hc hm
    (chord_swap i ht)
    (jets (C := C) (w := fun _ => g4) exit.rays hj) ⟨q,hq,hμ,hω⟩ links
  rw [hω] at H
  exact restore (O := Ω) (m := 3) (c := c) e hk he hμ H

theorem area5 {C : S → Mat 4} {c : Rn 5}
    (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (exit : Atlas.ExitAtlas ν₀ ι (μ.prod σ) (μ.prod μ) 4 t b)
    (ha : Initial exit.rays a) (s : Smoothing (μ.prod μ) 4 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2)
    (law : Cosine σ a ρ4)
    (f : Odd.Five G P Q g) (mG : Measurable G) (mP : Measurable P)
    (hj : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) g (t x) (b x) (d x))
    (hq : 0 < q) (hμ : μ.real univ = q*(μH[(4:ℝ)] (e '' Ω)ᶜ).toReal)
    (hω : 2*σ.real univ = q*(μH[(4:ℝ)] (Metric.sphere c 1)).toReal)
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 5) Y) (dir : U → Rn 5),
      fan.O = e '' Ω ∧ fan.c = c ∧ Corresponds fan exit.rays p a dir) :
    let A := q*(μH[(4:ℝ)] Ωᶜ).toReal
    let ω := q*(μH[(4:ℝ)] (Metric.sphere c 1)).toReal
    k^4*A ≤ ω ∧ (k^4*A = ω ↔ RoundAt Ω (0:Rn 5) (1/k)) := by
  have H := Main.area5 (O := e '' Ω) (c := c) exit.rays ha s hA hc hm
    (chord_swap i ht) law f mG mP
    (jets (C := C) (w := fun _ => g) exit.rays hj) ⟨q,hq,hμ,hω⟩ links
  rw [hω] at H
  exact restore (O := Ω) (m := 4) (c := c) e hk he hμ H

theorem area6 {C : S → Mat 5} {c : Rn 6}
    (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (exit : Atlas.ExitAtlas ν₀ ι (μ.prod σ) (μ.prod μ) 5 t b)
    (ha : Initial exit.rays a) (s : Smoothing (μ.prod μ) 5 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2)
    (hj : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) g6 (t x) (b x) (d x))
    (hq : 0 < q) (hμ : μ.real univ = q*(μH[(5:ℝ)] (e '' Ω)ᶜ).toReal)
    (hω : 2*σ.real univ = q*(μH[(5:ℝ)] (Metric.sphere c 1)).toReal)
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 6) Y) (dir : U → Rn 6),
      fan.O = e '' Ω ∧ fan.c = c ∧ Corresponds fan exit.rays p a dir) :
    let A := q*(μH[(5:ℝ)] Ωᶜ).toReal
    let ω := q*(μH[(5:ℝ)] (Metric.sphere c 1)).toReal
    k^5*A ≤ ω ∧ (k^5*A = ω ↔ RoundAt Ω (0:Rn 6) (1/k)) := by
  have H := Main.area6 (O := e '' Ω) (c := c) exit.rays ha s hA hc hm
    (chord_swap i ht)
    (jets (C := C) (w := fun _ => g6) exit.rays hj) ⟨q,hq,hμ,hω⟩ links
  rw [hω] at H
  exact restore (O := Ω) (m := 5) (c := c) e hk he hμ H

theorem area7 {C : S → Mat 6} {c : Rn 7}
    (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (exit : Atlas.ExitAtlas ν₀ ι (μ.prod σ) (μ.prod μ) 6 t b)
    (ha : Initial exit.rays a) (s : Smoothing (μ.prod μ) 6 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2)
    (law : Cosine σ a ρ6)
    (f : Odd.Seven G P Q g) (mG : Measurable G) (mP : Measurable P)
    (hj : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) g (t x) (b x) (d x))
    (hq : 0 < q) (hμ : μ.real univ = q*(μH[(6:ℝ)] (e '' Ω)ᶜ).toReal)
    (hω : 2*σ.real univ = q*(μH[(6:ℝ)] (Metric.sphere c 1)).toReal)
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 7) Y) (dir : U → Rn 7),
      fan.O = e '' Ω ∧ fan.c = c ∧ Corresponds fan exit.rays p a dir) :
    let A := q*(μH[(6:ℝ)] Ωᶜ).toReal
    let ω := q*(μH[(6:ℝ)] (Metric.sphere c 1)).toReal
    k^6*A ≤ ω ∧ (k^6*A = ω ↔ RoundAt Ω (0:Rn 7) (1/k)) := by
  have H := Main.area7 (O := e '' Ω) (c := c) exit.rays ha s hA hc hm
    (chord_swap i ht) law f mG mP
    (jets (C := C) (w := fun _ => g) exit.rays hj) ⟨q,hq,hμ,hω⟩ links
  rw [hω] at H
  exact restore (O := Ω) (m := 6) (c := c) e hk he hμ H

theorem area8 {C : S → Mat 7} {c : Rn 8} {M : Type*} [MeasurableSpace M] {ν : Measure M}
    [CompactSpace Y] (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (exit : Atlas.ExitAtlas ν₀ ι (μ.prod σ) (μ.prod μ) 7 t b)
    (ha : Initial exit.rays a) (s : Smoothing (μ.prod μ) 7 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (i : S → Y) (ht : ∀ x, t x = dist (i x.1) (i x.2) / 2)
    (law : Cosine σ a ρ7)
    (hR : ReillyData ν (μ.prod μ) (fun x => C x.2) (centered t (mean μ t)) (spectral t b (mean μ t)))
    (hj : ∀ᵐ x ∂μ.prod μ, HessianData (C x.2) (Eight.g (mean μ t x.1)) (t x) (b x) (d x))
    (hq : 0 < q) (hμ : μ.real univ = q*(μH[(7:ℝ)] (e '' Ω)ᶜ).toReal)
    (hω : 2*σ.real univ = q*(μH[(7:ℝ)] (Metric.sphere c 1)).toReal)
    (links : ∀ᵐ p ∂μ, ∃ (fan : Fan (Rn 8) Y) (dir : U → Rn 8),
      fan.O = e '' Ω ∧ fan.c = c ∧ Corresponds fan exit.rays p a dir) :
    let A := q*(μH[(7:ℝ)] Ωᶜ).toReal
    let ω := q*(μH[(7:ℝ)] (Metric.sphere c 1)).toReal
    k^7*A ≤ ω ∧ (k^7*A = ω ↔ RoundAt Ω (0:Rn 8) (1/k)) := by
  have H := Main.area8 (O := e '' Ω) (c := c) exit.rays ha s hA hc hm
    (chord_swap i ht) law (mean μ t) hR (spectral_integrable exit.rays hA (chord_bound i ht))
    (jets (C := C) (w := fun p => (Eight.g (mean μ t p))) exit.rays hj) ⟨q,hq,hμ,hω⟩ links
  rw [hω] at H
  exact restore (O := Ω) (m := 7) (c := c) e hk he hμ H

end BoundaryArea.Scaled
