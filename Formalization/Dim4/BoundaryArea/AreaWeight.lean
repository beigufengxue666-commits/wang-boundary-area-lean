import BoundaryArea.ExitDifferential
import BoundaryArea.ChartWeights

/-! 以局部正交图和真实命中弦构造正则集开性及 Jacobian 连续性。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance areaWeightTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : Type*} [TopologicalSpace P]
  {hc : (height4.boundaryForm M).lower 1}
  {D : (I4).boundary M → Dir → Mat 3}

structure ChartInput (P : Type*) [TopologicalSpace P] (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (D : (I4).boundary M → Dir → Mat 3) (p : (I4).boundary M) where
  inj : InjOn (landing hc c D p) (regularDirs D p)
  charts : ∀ θ ∈ regularDirs D p,
    Nonempty (MetricVolume.Charts (Space 3) (landing hc c D p) θ |(D p θ).det|)
  slices : Slices P (finiteCharts M) p (landing hc c D p '' regularDirs D p)
  along : ∀ θ ∈ regularDirs D p, FramedChord (polarAt hc c p) (landing hc c D p θ) θ
    (D p θ)
      (cosine hc c D (p,landing hc c D p θ))

namespace ChartInput
variable (d : ChartInput P hc c D p)

include d in
omit [MeasurableSpace M] [BorelSpace M] in
theorem domain_open : IsOpen (regularDirs D p) :=
  MetricVolume.open_of_charts (w:=fun u => |(D p u).det|) ⟨p,fun _ hu => if_neg hu⟩ d.charts

include d in
omit [MeasurableSpace M] [BorelSpace M] in
theorem hits {θ : Dir} (hu : θ ∈ regularDirs D p) :
    Hits (polarAt hc c p).toFlow θ (landing hc c D p θ) := by
  apply active_hit
  intro he
  change landing hc c D p θ = p at he
  have hl := (d.along θ hu).cols.length
  rw [Shot.length_eq,he,dist_self] at hl
  exact lt_irrefl _ hl

include d in
theorem weight_continuous : ContinuousOn (fun u => |(D p u).det|) (regularDirs D p) :=
  MetricVolume.weight_of_charts d.domain_open
    ((polarAt_full hc c p).hit_continuous hc (fun _ hu => d.hits hu))
    (fun _ hu => abs_pos.mpr hu) d.charts

def regularData : RegularInput P hc c D p :=
  ⟨d.domain_open,d.inj,d.weight_continuous,d.charts,d.slices,d.along⟩

end ChartInput

theorem area_from_charts4 [Nonempty ((I4).boundary M)] [T2Space P] (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower 1) (d : ∀ p, ChartInput P hc c D p)
    (a : ∀ p, LocalConstruction (d p).regularData.toMetricPaths.paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_polar4 hr hc (fun p => (d p).regularData) a

end BoundaryArea.Four
end
