import BoundaryArea.TangentMetric
import BoundaryArea.CurvatureForm
import BoundaryArea.OnePointBound

/-! 只使用给定的黎曼内积和模型图计算径向算子。导数沿模型像计算，
在内点化为通常 Fréchet 导数。不把不同图之间的相容性当成已证明的结论。 -/
noncomputable section
open Manifold Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gammaOn (g : E → Form E) (S : Set E) (x : E) : Symbols E :=
  symbols (g x) (fderivWithin ℝ g S x)

def curvatureOn (g : E → Form E) (S : Set E) (x : E) : Three E :=
  curvatureForm (gammaOn g S x) (fderivWithin ℝ (gammaOn g S) S x)

def radialOn (g : E → Form E) (S : Set E) (x v : E) : E →L[ℝ] E :=
  ((curvatureOn g S x).flip v).flip v

theorem radialOn_apply (g : E → Form E) (S : Set E) (x v u : E) :
    radialOn g S x v u = curvatureOn g S x u v v := rfl

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def operator (p : M) (v : TangentSpace I p) : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  let e := coframe I p
  let L := radialOn (metricIn I p) (range I) (extChartAt I p p) (e v)
  (liftAt I p p).toLinearMap.comp (L.toLinearMap.comp e.toLinearEquiv.toLinearMap)

theorem operator_eq (p : M) (v u : TangentSpace I p) :
    operator I p v u = liftAt I p p
      (curvatureOn (metricIn I p) (range I) (extChartAt I p p)
        (coframe I p u) (coframe I p v) (coframe I p v)) := rfl

theorem radial_zero (p : M) (v : TangentSpace I p) : operator I p v v = 0 := by
  rw [operator_eq,curvatureOn,equal_slots,map_zero]

end BoundaryArea.LC

namespace BoundaryArea.Four
open Intrinsic LC Rigidity
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Space 4) H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def ofMetric : Curvature I M where
  R := operator I
  radial := radial_zero I

def RicciSign : Prop := (ofMetric I M).nonnegative

variable {I M} [MeasurableSpace M] [BorelSpace M]
    {ι P : Type*} [TopologicalSpace P] [T2Space P] [Countable ι]
    [IsRiemannianManifold I M] [CompactSpace M] [Nonempty (I.boundary M)]
    {e : Parametrization (I.boundary M) 3 ι}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir}

theorem metric4 (T : Tensor I M) (hr : RicciSign I M) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (s : ∀ p, Paths (ofMetric I M) P c e T.matrix b p) (a : ∀ p, LocalConstruction (s p)) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (I.boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 4) 1) :=
  geometric4 T hr hc he s a

end BoundaryArea.Four
