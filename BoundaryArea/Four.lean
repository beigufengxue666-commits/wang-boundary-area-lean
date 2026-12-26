import BoundaryArea.PolarEquality
import BoundaryArea.Forms
import BoundaryArea.LocalSmoothing

/-! # 四维、k = 1、单极点换元的条件性入口
曲线变分、换元的局部坐标、极点局部微分以及散度逼近仍需从流形构造。
在此层不使用联合的射线族换元、联合散度逼近或归一化因子。 -/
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

theorem area4 [Nonempty (I.boundary M)] (hs : ShortCharts (I.interior M))
    (hb : Measurable b) (hc : ∀ x, ConvexForm (C x)) (hm : Measurable fun x => (C x).trace)
    (s : ∀ p, Scan P c e C b p)
    (a : ∀ p, Weak.LocalApprox p (s p).d) :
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
  have hhalf : Measurable (half : I.boundary M × I.boundary M → ℝ) :=
    (continuous_fst.dist continuous_snd).measurable.div_const _
  have hp := select_pole (a := fun u : Dir => inner ℝ (u:Space 4) (c:Space 4)) hhalf hb
    (fun x => congrArg (fun t : ℝ => t/2) (dist_comm x.2 x.1))
    (fun p => (s p).rays hb) (angle_positive c)
    (fun p => Eventually.of_forall fun u hu => ((s p).shot u ((s p).active hu)).1)
    (g:=g4) (k:=4) (C:=C)
    (fun p => single ((s p).rays hb) (Classical.choice (a p).smoothing) (Eventually.of_forall hc) hm (s p).jets
      (fun _ _ => by unfold g4; positivity) measurable_const (by norm_num)
      (fun ht hb hb' => (endpoint4 ht hb hb').1))
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have hω : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  have hi : Round (I.interior M) (c:Space 4) ↔ RoundAt (I.interior M) (0:Space 4) 1 := by
    simpa using round_scale (c := (c:Space 4)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.1.trans_eq hω),?_,?_⟩
  · intro he
    obtain ⟨p,hp'⟩ := hp.2 (ha.trans (he.trans hω.symm))
    exact hi.mp ((s p).rigid hb hs hp')
  · intro h
    have he := (hi.mpr h).hausdorff 3
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he

end BoundaryArea.Four
