import BoundaryArea.HeightShape
import Mathlib.Geometry.Manifold.Instances.Real

/-! 标准带边四维流形上的条件定理。法向、标架、第二基本形式、径向曲率均由度量确定。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology
open scoped Manifold
namespace BoundaryArea.Four
open Intrinsic LC Rigidity

def height4 : Height (𝓡∂ 4) where
  h := EuclideanSpace.proj (0 : Fin 4)
  nonzero := by
    intro h
    have he := congrArg (fun L : Space 4 →L[ℝ] ℝ => L (EuclideanSpace.single (0:Fin 4) (1:ℝ))) h
    change EuclideanSpace.single (0:Fin 4) (1:ℝ) 0 = 0 at he
    simp [EuclideanSpace.single_apply] at he
  model := range_modelWithCornersEuclideanHalfSpace 4

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ 4) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4) (fun x : M => TangentSpace (𝓡∂ 4) x)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡∂ 4) M] [CompactSpace M]
    [Nonempty ((𝓡∂ 4).boundary M)] {ι P : Type*} [TopologicalSpace P] [T2Space P] [Countable ι]
    {e : Parametrization ((𝓡∂ 4).boundary M) 3 ι} {c : Dir}
    {b : (𝓡∂ 4).boundary M × (𝓡∂ 4).boundary M → ℝ}

theorem standard4 (hr : RicciSign (𝓡∂ 4) M) (hc : (height4.boundaryForm M).lower 1)
    (he : ∀ p, ∃ ρ : Defining (height4.boundaryForm M) p, ρ.Extension)
    (s : ∀ p, MetricPaths P c e (height4.boundaryForm M).matrix b p)
    (a : ∀ p, LocalConstruction (s p).paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((𝓡∂ 4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((𝓡∂ 4).interior M) (0:Space 4) 1) :=
  halfSpace4 height4 hr hc he s a

end BoundaryArea.Four
