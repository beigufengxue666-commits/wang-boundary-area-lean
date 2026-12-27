import BoundaryArea.Surface
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! 有界坐标片的 Lipschitz 参数给出边界面积有限性。
允许参数片任意重叠，且不预设坐标面积的密度。 -/
noncomputable section
open MeasureTheory Metric Set Topology Filter Module
open scoped NNReal ENNReal
namespace BoundaryArea.Intrinsic

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

structure Parametrization (S : Type*) [MetricSpace S] (m : ℕ) (ι : Type*) where
  U : ι → Set (Space m)
  j : ι → Space m → S
  K : ι → ℝ≥0
  lip : ∀ i, LipschitzOnWith (K i) (j i) (U i)
  op : ∀ i, IsOpen (U i)
  bounded : ∀ i, Bornology.IsBounded (U i)
  cover : ∀ x : S, ∃ i, j i '' U i ∈ 𝓝 x

namespace Parametrization
variable {S ι : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {m : ℕ}
    (c : Parametrization S m ι)

theorem patch_finite (i : ι) :
    μH[(m:ℝ)] (c.j i '' c.U i) < ⊤ := by
  apply lt_of_le_of_lt ((c.lip i).hausdorffMeasure_image_le (Nat.cast_nonneg _))
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  · have h := (c.bounded i).isCompact_closure.measure_lt_top
      (μ := μH[(finrank ℝ (Space m):ℝ)])
    apply lt_of_le_of_lt (measure_mono subset_closure)
    simpa [Space] using h

include c in
theorem finite [CompactSpace S] : IsFiniteMeasure (μH[(m:ℝ)] : Measure S) := by
  haveI : IsLocallyFiniteMeasure (μH[(m:ℝ)] : Measure S) := by
    constructor
    intro x
    obtain ⟨i,hi⟩ := c.cover x
    exact ⟨_,hi,c.patch_finite i⟩
  infer_instance

theorem ae [Countable ι] {P : S → Prop}
    (hp : ∀ i, ∀ᵐ x ∂μH[(m:ℝ)], x ∈ c.U i → P (c.j i x)) :
    ∀ᵐ y ∂μH[(m:ℝ)], P y := by
  have h : ∀ y, ∃ i, y ∈ c.j i '' c.U i := by
    intro y
    obtain ⟨i,hi⟩ := c.cover y
    exact ⟨i,mem_of_mem_nhds hi⟩
  have hh := transfer (P := P) c.U c.j c.K c.lip h (by simpa [Space] using hp)
  simpa [Space] using hh

end Parametrization
end BoundaryArea.Intrinsic
