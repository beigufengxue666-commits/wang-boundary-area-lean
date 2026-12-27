import BoundaryArea.WallBent
import BoundaryArea.CutCorner
import BoundaryArea.BoundaryCover

/-! 从半空间的度量及第二基本形式下界直接得到短线的内部性。
四维刚性入口不再要求外部距离延拓。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance bundleTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem wall_short (hc : (height4.boundaryForm M).lower 1) :
    ShortCharts ((I4).interior M) := by
  apply short_iff_strict.mpr
  intro q hq
  have hh : q ∈ (I4).boundary M := by rwa [← ModelWithCorners.compl_interior]
  let p : (I4).boundary M := ⟨q,hh⟩
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨g,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hb := height_bent hc p he hg
  obtain ⟨d⟩ := normal_disk hg (by simpa using hd)
  obtain ⟨U,hU,hu⟩ := d.strict_corner he height4.model (height4.zero_height p) hb
  exact ⟨U,hU,fun a ha b hb' _ => hu a ha b hb'⟩

variable [CompactSpace M]

theorem metric_segments (hc : (height4.boundaryForm M).lower 1) :
    Segments ((I4).interior M) :=
  inside_segments I4 (wall_short hc)

variable [MeasurableSpace M] [BorelSpace M] [Nonempty ((I4).boundary M)]
    {P : Type*} [TopologicalSpace P] [T2Space P] {c : Dir}
    {b : (I4).boundary M × (I4).boundary M → ℝ}

theorem no_extension4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (s : ∀ p, MetricPaths P c (finiteCharts M) (height4.boundaryForm M).matrix b p)
    (a : ∀ p, LocalConstruction (s p).paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  direct_area4 (wall_short hc) ((height4.boundaryForm M).convex hc)
    (fun p => (s p).paths.scan hr) (fun p hq => ((a p).prepared hr hq).approx)

end BoundaryArea.Four
