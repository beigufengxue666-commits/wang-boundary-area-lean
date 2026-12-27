import Eight.Volume
/-! 在任一延拓图的内部同时识别体积密度及其测度换元。 -/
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
local instance integrateBodyTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem MetricVolume
local notation "φ" => extChartAt I8
local notation "E" => Space 8
variable (hc : (height8.boundaryForm M).lower 1)

def region (p : M) := interior (φ p).target

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] in
theorem region_iff {p : M} {z : E} :
    z ∈ region p ↔ z ∈ (φ p).target ∧ (φ p).symm z ∈ (I8).interior M := by
  let T := φ p
  constructor
  · intro hz
    have ht : z ∈ T.target := interior_subset hz
    refine ⟨ht,chart_interior (T.map_target ht) ?_⟩
    rw [T.right_inv ht]
    exact interior_mono (extChartAt_target_subset_range (I:=I8) p) hz
  rintro ⟨ht,hi⟩
  have hz := interior_chart (T.map_target ht) hi
  rw [T.right_inv ht] at hz
  have hm := extChartAt_target_mem_nhdsWithin_of_mem (I:=I8) ht
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at hm
  exact mem_interior_iff_mem_nhds.mpr hm

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] in
theorem region_image (p : M) :
    (φ p).symm '' region p = (φ p).source ∩ (I8).interior M := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(φ p).map_target (region_iff.mp hz).1,(region_iff.mp hz).2⟩
  rintro ⟨hs,hi⟩
  refine ⟨φ p x,region_iff.mpr ⟨(φ p).map_source hs,?_⟩,(φ p).left_inv hs⟩
  rwa [(φ p).left_inv hs]

include hc in
theorem coordinate_frames (p : M) :
    Frames (φ p).symm (region p) (fun z => gram coord (metricIn I8 p z)) ∧
    ∀ z ∈ region p, 0 < (gram coord (metricIn I8 p z)).det := by
  have aux (z : E) (hz : z ∈ region p) :
      ∃ (Q : OpenPartialHomeomorph M E) (D : E →L[ℝ] E),
      (φ p).symm z ∈ Q.source ∧ OrthogonalChart Q ((φ p).symm z) ∧
      HasStrictFDerivAt (Q ∘ (φ p).symm) D z ∧ Function.Injective D ∧
      ∀ i j, gram coord (metricIn I8 p z) i j = inner ℝ (D (axis i)) (D (axis j)) := by
    obtain ⟨ht,hi⟩ := region_iff.mp hz
    have hf := frame_at hc ((φ p).map_target ht) hi
    rwa [(φ p).right_inv ht] at hf
  constructor
  · intro z hz
    obtain ⟨Q,D,hQ,ho,hd,_,he⟩ := aux z hz
    exact ⟨Q,D,hQ,ho,hd,he⟩
  intro z hz
  obtain ⟨_,D,_,_,_,hi,he⟩ := aux z hz
  have hd : D.det ≠ 0 := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).isUnit_det'.ne_zero
  have hp : 0 < density (gram coord (metricIn I8 p z)) := (jacobian D he).symm ▸ abs_pos.mpr hd
  exact Real.sqrt_pos.mp hp

variable [MeasurableSpace M] [BorelSpace M]
include hc in
theorem integral_body (p : M) {a : M → ℝ} (ha : Measurable a) :
    (∫ y in (φ p).source ∩ (I8).interior M, a y ∂mass M) =
      ∫ z in region p, volumeDensity coord (metricIn I8 p) z * a ((φ p).symm z) ∂volume := by
  have hj : ContinuousOn (φ p).symm (region p) := fun _ hz =>
    (continuousAt_extChartAt_symm'' (region_iff.mp hz).1).continuousWithinAt
  have hi : InjOn (φ p).symm (region p) := (φ p).symm.injOn.mono interior_subset
  obtain ⟨hf,hp⟩ := coordinate_frames hc p
  obtain ⟨F,hF,h⟩ := parametrized isOpen_interior hj hi hp hf
  rw [← region_image p]
  exact Coordinates.integral (m:=8) (by simpa using euclidean) hF h ha

end Body

end BoundaryArea.Eight
end
