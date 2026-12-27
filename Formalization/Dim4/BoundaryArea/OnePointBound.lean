import BoundaryArea.GeometricData

/-! 面积不等式只需一个极点，也不需要跨越边界的短测地线延拓。
以扩充实数直接比较，排除无穷大在 toReal 下被写成零的歧义。 -/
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
    {e : Parametrization (I.boundary M) 3 ι}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M} {R : Curvature I M}

theorem upper4 (T : Tensor I M) (hr : R.nonnegative) (hc : T.lower 1)
    (hQ : HasChart p) (s : Paths R P c e T.matrix b p) (a : LocalConstruction s) :
    μH[(3:ℝ)] (I.boundary M) ≤ μH[(3:ℝ)] (sphere (0:Space 4) 1) := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : CompactSpace (I.boundary M) := by
    have h : IsClosed (I.boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := e.finite
  have hp := ((s.scan hr).direct (T.convex hc)
    (Classical.choice (a.prepared hr hQ).approx.smoothing)).1
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have hω : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  have hm : μH[(3:ℝ)] (I.boundary M) ≠ ⊤ := by
    have hb := measure_ne_top (surface (I.boundary M)) univ
    have he := boundary_area (Y:=M) I 3
    rw [ModelWithCorners.compl_interior] at he
    simpa using (he.symm.trans_ne hb)
  exact (ENNReal.ofReal_toReal hm).symm.le.trans
    ((ENNReal.ofReal_le_ofReal (ha.symm.trans_le (hp.trans_eq hω))).trans ENNReal.ofReal_toReal_le)

end BoundaryArea.Four
