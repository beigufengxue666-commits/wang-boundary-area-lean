import BoundaryArea.Interior
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # 从坐标 Lebesgue 零测到边界 Hausdorff 零测
允许目标图重叠。只用正向 Lipschitz，不预设面积公式。 -/
noncomputable section
open Set MeasureTheory Metric Filter Module
open scoped NNReal ENNReal
namespace BoundaryArea.Intrinsic

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1100000 in
theorem null_on_image {d : ℝ} (hd : 0 ≤ d) {K : ℝ≥0} {s : Set X} {f : X → Y}
    (hf : LipschitzOnWith K f s) {P : Y → Prop}
    (hp : ∀ᵐ x ∂μH[d], x ∈ s → P (f x)) :
    ∀ᵐ y ∂μH[d], y ∈ f '' s → P y := by
  let N := {x | x ∈ s ∧ ¬ P (f x)}
  have hn : μH[d] N = 0 :=
    measure_mono_null (fun z (hx : z ∈ N) (h : z ∈ s → P (f z)) => hx.2 (h hx.1)) (ae_iff.mp hp)
  have hi : μH[d] (f '' N) = 0 := by
    have h := (hf.mono (show N ⊆ s from fun _ h => h.1)).hausdorffMeasure_image_le hd
    rw [hn,mul_zero] at h
    exact le_zero_iff.mp h
  apply ae_iff.mpr
  refine measure_mono_null ?_ hi
  intro y hy
  by_contra hh
  apply hy
  rintro ⟨x,hx,rfl⟩
  exact of_not_not fun h => hh ⟨x,⟨hx,h⟩,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem transfer {ι : Type*} [Countable ι] {P : Y → Prop} (U : ι → Set E)
    (j : ι → E → Y) (K : ι → ℝ≥0) (hl : ∀ i, LipschitzOnWith (K i) (j i) (U i))
    (hs : ∀ y, ∃ i, y ∈ j i '' U i)
    (hp : ∀ i, ∀ᵐ x ∂μH[(finrank ℝ E:ℝ)], x ∈ U i → P (j i x)) :
    ∀ᵐ y ∂μH[(finrank ℝ E:ℝ)], P y := by
  have h := ae_all_iff.mpr (fun i => null_on_image (P := P)
    (Nat.cast_nonneg _) (hl i) (hp i))
  filter_upwards [h] with y hy
  obtain ⟨i,hi⟩ := hs y
  exact hy i hi

theorem subspace_area (s : Set Y) (m : ℕ) :
    μH[(m:ℝ)] (univ : Set s) = μH[(m:ℝ)] s := by
  have h := (show Isometry (Subtype.val : s → Y) from isometry_subtype_coe).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg m)) (univ : Set s)
  simpa using h.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundary_area {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H Y] (m : ℕ) :
    μH[(m:ℝ)] (univ : Set (I.boundary Y)) = μH[(m:ℝ)] (I.interior Y)ᶜ := by
  rw [subspace_area,ModelWithCorners.compl_interior]

end BoundaryArea.Intrinsic
