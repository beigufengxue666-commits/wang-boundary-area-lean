import Eight.FlatDiv
import Eight.IntegrateBody
import Eight.HalfExtend

/-! 一个坐标片上的散度积分恒等式。体积和边界面积采用同一个七维归一化因子。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
open Set Filter Topology MeasureTheory Manifold
namespace BoundaryArea.Eight.Body
open LC Neumann Intrinsic Problem
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
local notation "E" => Space 8

theorem above_eq : above = interior (range I8) :=
  (interior_range_modelWithCornersEuclideanHalfSpace 8).symm

theorem divergence_closed {V : E → E} (hv : ContDiffOn ℝ 1 V (range I8))
    (hc : HasCompactSupport V) :
    (∫ z in above, coord.tr (fderiv ℝ V z) ∂volume) =
      ∫ y, -height8.h (V (wall y)) ∂volume := by
  rw [height8.model] at hv
  obtain ⟨W,hW,hcW,he⟩ := extend_compact hv hc
  change EqOn W V {x | 0 ≤ height8.h x} at he
  rw [← height8.model] at he
  refine Eq.trans ?_ ((flat_divergence hW hcW).trans ?_)
  · apply setIntegral_congr_fun
    · rw [above_eq]; exact isOpen_interior.measurableSet
    intro z hz
    rw [above_eq] at hz
    have h := he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hz)
    exact congrArg coord.tr (h.fderiv_eq (𝕜:=ℝ)).symm
  · apply integral_congr_ae
    filter_upwards with y
    have hm : wall y ∈ range I8 := by
      rw [height8.model]
      change 0 ≤ height8.h (wall y)
      exact (wall_zero y).ge
    rw [he hm]

end BoundaryArea.Eight.Body
end

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance chartIntegralTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M] [Nonempty ((I8).boundary M)]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

theorem chart_integral (hc : (height8.boundaryForm M).lower 1)
    {a : M → ℝ} {b : B → ℝ} {V : E → E}
    (ha : Measurable a) (hb : Measurable b)
    (ha₀ : ∀ x ∉ (φ p).source, a x = 0)
    (hb₀ : ∀ x : B, (x:M) ∉ (φ p).source → b x = 0)
    (hv : ContDiffOn ℝ 1 V S) (hk : HasCompactSupport V)
    (hd : ∀ z ∈ above, coord.tr (fderiv ℝ V z) =
      (region p).indicator (fun t => volumeDensity coord (metricIn I8 p) t * a ((φ p).symm t)) z)
    (hn : ∀ y, -height8.h (V (wall y)) =
      (face p).indicator (fun t => Real.sqrt (minor (metricIn I8 p) (wall t)).det * b (surfaceMap p t)) y) :
    (∫ x, a x ∂physical M) = ∫ x, b x ∂surface B := by
  have hf : Density.mass B = Density.factor • surface B := by
    simp only [Density.mass,surface,Nat.cast_ofNat]
  have hr : region p ⊆ above := by
    rw [above_eq]
    exact interior_mono (extChartAt_target_subset_range (I:=I8) p)
  have hs : MeasurableSet (φ p).source := (isOpen_extChartAt_source (I:=I8) p).measurableSet
  have hi : MeasurableSet (region p) := isOpen_interior.measurableSet
  have ht := divergence_closed hv hk
  rw [setIntegral_congr_fun (show MeasurableSet above by rw [above_eq];exact isOpen_interior.measurableSet) hd,
    setIntegral_indicator hi,inter_eq_self_of_subset_right hr,← integral_body hc p ha] at ht
  simp_rw [hn] at ht
  rw [integral_indicator (face_open p).measurableSet,← integral_face hc p hb,
    ← Measure.restrict_restrict hs,← physical_scaled,hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero ha₀,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:={x : B | (x:M) ∈ (φ p).source}) hb₀,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure] at ht
  exact smul_right_injective ℝ Density.factor_pos.ne' ht

end Body


end BoundaryArea.Eight
end