import Eight.BranchMeasure
import Eight.KernelRegular

/-! 在原始坐标片中构造自然体积测度与坐标推前测度的比较常数。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance resolventTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Flat
variable (hc : (height8.boundaryForm M).lower 1)

include hc in
theorem chart_mass (p : M) {T : Set M} (ht : MeasurableSet T)
    (hs : T ⊆ (φ p).source ∩ (I8).interior M) :
    mass M T = ∫⁻ z in φ p '' T, ENNReal.ofReal (volumeDensity coord (metricIn I8 p) z) := by
  have hj : ContinuousOn (φ p).symm (region p) := fun _ hz =>
    (continuousAt_extChartAt_symm'' (region_iff.mp hz).1).continuousWithinAt
  have hi : InjOn (φ p).symm (region p) := (φ p).symm.injOn.mono interior_subset
  obtain ⟨hf,hp⟩ := coordinate_frames hc p
  obtain ⟨F,hF,hg⟩ := parametrized isOpen_interior hj hi hp hf
  have he := Coordinates.measured (m:=8) (by simpa using euclidean) hF hg
  simp only [Nat.cast_ofNat] at he
  have h₀ : (mass M).restrict ((φ p).symm '' region p) T = mass M T := by
    rw [Measure.restrict_apply ht,region_image,inter_eq_self_of_subset_left hs]
  rw [← h₀,mass,region,he,Measure.map_apply hg.mx ht,withDensity_apply _ (hg.mx ht)]
  rw [← lintegral_indicator (hg.mx ht)]
  have hm : MeasurableSet (φ p '' T) :=
    ht.image_of_continuousOn_injOn
      (fun x hx => (continuousAt_extChartAt' (hs hx).1).continuousWithinAt)
      ((φ p).injOn.mono (hs.trans inter_subset_left))
  rw [← lintegral_indicator hm]
  apply lintegral_congr
  intro z
  have hmem : z ∈ φ p '' T ↔ z ∈ region p ∧ F z ∈ T := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hv := (hs hx).1
      have hr : φ p x ∈ region p :=
        region_iff.mpr ⟨(φ p).map_source hv,by rw [(φ p).left_inv hv];exact (hs hx).2⟩
      exact ⟨hr,by rw [hF hr,(φ p).left_inv hv]; exact hx⟩
    rintro ⟨hz,hx⟩
    rw [hF hz] at hx
    exact ⟨_,hx,(φ p).right_inv (interior_subset hz)⟩
  by_cases hz : z ∈ interior (φ p).target
  · by_cases hm : F z ∈ T
    · rw [indicator_of_mem (hmem.mpr ⟨hz,hm⟩),indicator_of_mem
        (show z ∈ F ⁻¹' T from hm),indicator_of_mem hz]
      rfl
    rw [indicator_of_notMem (show z ∉ F ⁻¹' T from hm),
      indicator_of_notMem (mt (fun h => (hmem.mp h).2) hm)]
  rw [indicator_of_notMem (mt (fun h => (hmem.mp h).1) hz)]
  by_cases h : z ∈ F ⁻¹' T
  · rw [indicator_of_mem h,indicator_of_notMem hz,ENNReal.ofReal_zero]
  rw [indicator_of_notMem h]

def chartDensity (p : M) (z : E) :=
  ((Density.factor⁻¹ : ℝ≥0):ℝ) * volumeDensity coord (metricIn I8 p) z

include hc in
theorem chart_physical (p : M) {T : Set M} (ht : MeasurableSet T)
    (hs : T ⊆ (φ p).source ∩ (I8).interior M) :
    physical M T = ∫⁻ z in φ p '' T, ENNReal.ofReal (chartDensity p z) := by
  rw [physical,Measure.restrict_apply ht,inter_eq_self_of_subset_left (hs.trans inter_subset_right)]
  change ((Density.factor⁻¹:ℝ≥0):ℝ≥0∞)*mass M T = _
  rw [chart_mass hc p ht hs]
  simp only [chartDensity, ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
  rw [lintegral_const_mul' _ _ (by simp)]

include hc in
theorem chart_compare {p : M} {g : E → Form E} (hg : MetricAt g (φ p p))
    (he : EqOn g (metricIn I8 p) S) :
    ∃ (r : ℝ≥0) (U : Set M), 0 < r ∧ U ∈ 𝓝 p ∧ U ⊆ (φ p).source ∧
      Flat.Compare (physical M) (U ∩ (I8).interior M) (φ p) r := by
  have h₀ : 0 < (gram coord (g (φ p p))).det := by
    rw [he (show φ p p ∈ S from mem_range_self _)]
    exact gram_positive (mem_extChartAt_source p)
  let w := fun z => ((Density.factor⁻¹:ℝ≥0):ℝ) * volumeDensity coord g z
  have hw : ContinuousAt w (φ p p) := continuousAt_const.mul
    (density_regular coord (hg.smooth.of_le (by norm_num)) h₀).continuousAt
  have hw' : 0 < w (φ p p) := mul_pos (by
    have hp := Density.factor_pos; positivity) (Real.sqrt_pos.mpr h₀)
  obtain ⟨r,hr,h⟩ := Flat.positive_bounds (hw.tendsto.comp (continuousAt_extChartAt (I:=I8) p)) hw'
  let U := (φ p).source ∩ {x | w (φ p x) ≤ r ∧ 1 ≤ r * w (φ p x)}
  have hu : U ∈ 𝓝 p := inter_mem ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source _)) h
  refine ⟨r,U,hr,hu,inter_subset_left,?_⟩
  have hj : U ∩ (I8).interior M ⊆ (φ p).source ∩ (I8).interior M :=
    fun _ hx => ⟨hx.1.1,hx.2⟩
  have ht (T : Set M) (hh : T ⊆ U ∩ (I8).interior M) :
      MeasurableSet T → MeasurableSet (φ p '' T) := fun hm =>
    hm.image_of_continuousOn_injOn
     (fun x hx => (continuousAt_extChartAt' (hh hx).1.1).continuousWithinAt)
     ((φ p).injOn.mono (hh.trans (hj.trans inter_subset_left)))
  have hh (T : Set M) (hT : T ⊆ U ∩ (I8).interior M) (z : E) (hz : z ∈ φ p '' T) :
      chartDensity p z ≤ r ∧ 1 ≤ r * chartDensity p z := by
    obtain ⟨x,hx,rfl⟩ := hz
    have hn : chartDensity p (φ p x) = w (φ p x) := by
      simp only [chartDensity,w,volumeDensity,he (show φ p x ∈ S from mem_range_self _)]
    rw [hn]
    exact (hT hx).1.2
  constructor
  · intro T hm hs
    rw [chart_physical hc p hm (hs.trans hj),← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (ht T hs hm)] with z hz
    exact (ENNReal.ofReal_le_ofReal (hh T hs z hz).1).trans_eq ENNReal.ofReal_coe_nnreal
  intro T hm hs
  rw [chart_physical hc p hm (hs.trans hj),← lintegral_const_mul' _ _ (by simp)]
  have hl := setLIntegral_const (μ:=volume) (φ p '' T) (1:ℝ≥0∞)
  rw [one_mul] at hl
  rw [← hl]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (ht T hs hm)] with z hz
  simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    using ENNReal.ofReal_le_ofReal (hh T hs z hz).2
end Body


end BoundaryArea.Eight
end
