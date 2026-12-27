import BoundaryArea.Eight
import BoundaryArea.Compare
import BoundaryArea.Reilly

/-! # 八维，加入谱积分的面积比较 -/
noncomputable section
open MeasureTheory Set Filter
namespace BoundaryArea
open Radial Two

variable {S U M : Type*} [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace M]
    {μ : Measure S} {σ : Measure U} {ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t b d : S × S → ℝ} {a : U → ℝ} {ω : ℝ} {C : S → Mat 7}

def centered (t : S × S → ℝ) (c : S → ℝ) (x : S × S) :=
  1 - 2*t x ^ 2 - c x.1

def spectral (t b : S × S → ℝ) (c : S → ℝ) (x : S × S) :=
  X8 (t x) (b x) (c x.1)

theorem comparison8 (c : S → ℝ)
    (r : Rays (μ.prod σ) (μ.prod μ) 7 t b)
    (ha : Initial r a) (hw : Normalized σ a 7 Eight.weight ω)
    (s : Smoothing (μ.prod μ) 7 (avg d)) (hA : 0 < μ.real univ)
    (hc : ∀ᵐ p ∂μ, ConvexForm (C p)) (hm : Measurable fun p => (C p).trace)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (hj : ∀ᵐ x ∂μ.prod μ, BoundaryJet (C x.2) (Eight.g (c x.1)) (t x) (b x) (d x))
    (hR : ReillyData ν (μ.prod μ) (fun x => C x.2) (centered t c) (spectral t b c))
    (hi : Integrable (spectral t b c) (μ.prod μ)) :
    PairResult r C a (22/1875) (12/8750) ω := by
  have hx : ∀ᵐ x ∂μ.prod μ, ConvexForm (C x.2) := Measure.quasiMeasurePreserving_snd.ae hc
  have hpos := hR.nonneg hx hi
  refine Two.compare (g := fun x => Eight.g (c x.1))
    (L := fun x => (31/625)*spectral t b c x)
    r ha hw s hA hc hm hs (by norm_num) (by norm_num) (hi.const_mul _) ?_ hj ?_ ?_
  · rw [integral_const_mul]
    exact mul_nonneg (by norm_num) hpos
  · filter_upwards [r.regular] with x hx'
    exact Eight.g_lower hx'.1 _
  · filter_upwards [r.regular, ae_swap r.regular, hs] with x hx' hy hsym
    unfold spectral
    rw [hsym]
    have h := Eight.pair hx'.1 hx'.2.1 hy.2.1 hx'.2.2 hy.2.2 (c x.1) (c x.swap.1)
    apply le_trans h
    exact le_of_eq (add_comm _ _)

end BoundaryArea
