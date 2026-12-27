import BoundaryArea.ChartNull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! 局部双 Lipschitz 坐标蕴含 Hausdorff 测度局部有限且每个非空开集有正测度。 -/
noncomputable section
open MeasureTheory Filter Metric Set Topology Module
open scoped NNReal ENNReal
namespace BoundaryArea.Intrinsic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {x : X} {K : ℝ≥0} {P : X → E}

theorem chart_local_finite (he : finrank ℝ E = m) (hp : ContinuousAt P x)
    {U : Set X} (hu : U ∈ 𝓝 x)
    (hl : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ K * dist (P a) (P b)) :
    ∃ s ∈ 𝓝 x, μH[(m:ℝ)] s < ⊤ := by
  let s := U ∩ P ⁻¹' closedBall (P x) 1
  have hs : s ∈ 𝓝 x := inter_mem hu (hp.preimage_mem_nhds (closedBall_mem_nhds _ zero_lt_one))
  have h : AntilipschitzWith K (fun y : s => P y) :=
    AntilipschitzWith.of_le_mul_dist fun a b => hl a a.property.1 b b.property.1
  have hi : (fun y : s => P y) '' univ ⊆ closedBall (P x) 1 := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property.2
  refine ⟨s,hs,?_⟩
  rw [← subspace_area]
  apply lt_of_le_of_lt (h.le_hausdorffMeasure_image (Nat.cast_nonneg _) univ)
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  · apply lt_of_le_of_lt (measure_mono hi)
    rw [← he]
    exact (isCompact_closedBall _ _).measure_lt_top

theorem chart_positive (he : finrank ℝ E = m) (hp : LipschitzWith K P)
    (hi : ∀ s ∈ 𝓝 x, P '' s ∈ 𝓝 (P x)) {s : Set X} (hs : s ∈ 𝓝 x) :
    0 < μH[(m:ℝ)] s := by
  have h := hp.hausdorffMeasure_image_le (Nat.cast_nonneg m) s
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,mul_zero,← he] at h
  exact (Measure.measure_pos_of_mem_nhds (μ := μH[(finrank ℝ E:ℝ)]) (hi s hs)).not_ge h

end BoundaryArea.Intrinsic
