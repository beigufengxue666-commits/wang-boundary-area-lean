import BoundaryArea.DirectPole

/-! 同时消去 b 的联合可测性与 H 的可测性。 -/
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

theorem direct_area4 [Nonempty (I.boundary M)] (hs : ShortCharts (I.interior M))
    (hc : ∀ x, ConvexForm (C x))
    (s : ∀ p, Scan P c e C b p)
    (a : ∀ p, HasChart p → Weak.LocalApprox p (s p).d) :
    let A := (μH[(3:ℝ)] (I.boundary M)).toReal
    let ω := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ ω ∧ (A = ω ↔ RoundAt (I.interior M) (0:Space 4) 1) := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : CompactSpace (I.boundary M) := by
    have h : IsClosed (I.boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := e.finite
  let z := Classical.choice (inferInstance : Nonempty (I.boundary M))
  have hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p := by
    filter_upwards [(s z).slices.full (by norm_num)] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact (s z).at_endpoint u hu
  let f := fun p h => Classical.choice (a p h).smoothing
  have hp : (surface (I.boundary M)).real univ ≤ 2*(directions 3 c).real univ := by
    by_cases hm : surface (I.boundary M) = 0
    · rw [hm]
      simp
    · haveI : NeZero (surface (I.boundary M)) := ⟨hm⟩
      obtain ⟨p,hp⟩ := hg.exists
      exact ((s p).direct hc (f p hp)).1
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have hω : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  have hi : Round (I.interior M) (c:Space 4) ↔ RoundAt (I.interior M) (0:Space 4) 1 := by
    simpa using round_scale (c := (c:Space 4)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.trans_eq hω),?_,?_⟩
  · intro he
    exact hi.mp (direct_pole hs hc s hg f (ha.trans (he.trans hω.symm)))
  · intro h
    have he := (hi.mpr h).hausdorff 3
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he

end BoundaryArea.Four
