import BoundaryArea.Four
import BoundaryArea.Collar
import BoundaryArea.LocalFields

/-! # 边界张量与局部几何数据到四维结论
这里仍有显式构造前提。特别是 Scan 需要实际 Jacobi 方程、变分和端点图；
Prepared 需要局部场及其一、二阶坐标表达。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {ι P : Type*} [TopologicalSpace P] [T2Space P] [Countable ι]
    [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem fromLocalGeometry [Nonempty (I.boundary M)] (T : Tensor I M) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (hb : Measurable b) (hm : Continuous fun x => (T.matrix x).trace)
    (s : ∀ p, Scan P c e T.matrix b p) (a : ∀ p, Prepared (s p)) :
    let A := (μH[(3:ℝ)] (I.boundary M)).toReal
    let ω := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ ω ∧ (A = ω ↔ RoundAt (I.interior M) (0:Space 4) 1) :=
  area4 (short_of_extension hc he) hb (T.convex hc) hm.measurable s
    (fun p => (a p).approx)

theorem rescaled [Nonempty (I.boundary M)] (T : Tensor I M) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (hb : Measurable b) (hm : Continuous fun x => (T.matrix x).trace)
    (s : ∀ p, Scan P c e T.matrix b p) (a : ∀ p, Prepared (s p))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {k : ℝ} (hk : 0 < k) (i : Z ≃ M) (hi : ∀ x y, dist (i x) (i y) = k * dist x y)
    {O : Set Z} (ho : i '' O = I.interior M) :
    let A := (μH[(3:ℝ)] Oᶜ).toReal
    let ω := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    k^3*A ≤ ω ∧ (k^3*A = ω ↔ RoundAt O (0:Space 4) (1/k)) := by
  have H := fromLocalGeometry T hc he hb hm s a
  dsimp only at H ⊢
  have hA := scale_area i hk hi 3 Oᶜ
  rw [i.image_compl,ho,ModelWithCorners.compl_interior] at hA
  have hR : RoundAt (I.interior M) (0:Space 4) 1 ↔ RoundAt O (0:Space 4) (1/k) := by
    have hj := round_scale (c:=(0:Space 4)) (O:=O) i hk hi
    rw [ho] at hj
    exact hj
  norm_num at hA
  rw [← hA,← hR]
  exact H

end BoundaryArea.Four
