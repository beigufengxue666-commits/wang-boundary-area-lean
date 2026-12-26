import BoundaryArea.Polar
import BoundaryArea.Parametrization
import BoundaryArea.Forms

/-! 边界每点的实际切空间。在给定单位法向的正交补上表达第二基本形式。
法向场选取、第二基本形式的几何构造仍独立于本节。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Submodule
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

abbrev PlaneAt (x : I.boundary M) (ν : TangentSpace I (x:M)) := (ℝ ∙ ν)ᗮ

structure Tensor (I : ModelWithCorners ℝ (Space 4) H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] where
  ν : ∀ x : I.boundary M, TangentSpace I (x:M)
  unit : ∀ x, ‖ν x‖ = 1
  C : ∀ x, PlaneAt x (ν x) →ₗ[ℝ] PlaneAt x (ν x) →ₗ[ℝ] ℝ
  symm : ∀ x u v, C x u v = C x v u
  frame : ∀ x, Fin 3 → PlaneAt x (ν x)
  orth : ∀ x, Orthonormal ℝ (frame x)

namespace Tensor
variable (T : Tensor I M)

def matrix (x : I.boundary M) := entries (T.C x) (T.frame x)

def lower (k : ℝ) : Prop := ∀ x u, k * ‖u‖^2 ≤ T.C x u u

theorem normalized {k : ℝ} (hk : 0 < k) (h : T.lower k) (x : I.boundary M) :
    ConvexForm (k⁻¹ • T.matrix x) :=
  convex_of_lower _ _ hk (T.orth x) (T.symm x) (h x)

theorem convex (h : T.lower 1) (x : I.boundary M) : ConvexForm (T.matrix x) := by
  simpa using T.normalized zero_lt_one h x

end Tensor
end BoundaryArea.Four
