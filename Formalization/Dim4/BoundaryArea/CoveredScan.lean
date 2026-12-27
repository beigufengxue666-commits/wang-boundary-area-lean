import BoundaryArea.FullCoverage

/-! 在正则出口像满测时直接作积分比较并推出等号刚性。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

structure CoveredScan (c : Dir)
    (C : I.boundary M → Mat 3)
    (b : I.boundary M × I.boundary M → ℝ) (p : I.boundary M) where
  flow : Polar (Space 4) p
  X : Dir → I.boundary M
  D : Dir → Mat 3
  d : I.boundary M → ℝ
  localMap : MetricVolume.RegularMap (Space 3) X (fun u => |(D u).det|) {u | (D u).det ≠ 0}
  inward : {u | (D u).det ≠ 0} ⊆ facing c
  full : ∀ᵐ x ∂surface (I.boundary M), x ∈ X '' {u | (D u).det ≠ 0}
  shot : ∀ u, (D u).det ≠ 0 →
    b (X u,p) = inner ℝ (u:Space 4) (c:Space 4) ∧
    ∃ j, Nonempty (Shot flow (X u) u (C (X u)) (D u) (b (p,X u)) (d (X u)) j)

namespace CoveredScan
variable {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}
    (s : CoveredScan c C b p)

def J (u : Dir) := |(s.D u).det| * b (p,s.X u)

variable [IsRiemannianManifold I M]

theorem measured (u : Dir) (h : (s.D u).det ≠ 0) :
    Nonempty (Shot s.flow (s.X u) u (C (s.X u)) (s.D u) (b (p,s.X u)) (s.d (s.X u)) (s.J u)) := by
  obtain ⟨j,⟨w⟩⟩ := (s.shot u h).2
  have he : s.J u = j := (eq_div_iff w.positive.ne').mp w.exit.det
  rw [he]
  exact ⟨w⟩

end CoveredScan

variable {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem CoveredScan.at_endpoint (s : CoveredScan c C b p) (u : Dir) (hu : (s.D u).det ≠ 0) :
    HasChart (s.X u) := by
  obtain ⟨q⟩ := s.localMap.charts u hu
  exact ⟨q.Q,q.hq⟩

theorem CoveredScan.extend_angle (s : CoveredScan c C b p)
    {T : Set (I.boundary M)} (hd : Dense T) (ht : ∀ x ∈ T, HasChart x → half (p,x) = b (x,p))
    (u : Dir) (hu : (s.D u).det ≠ 0) :
    half (p,s.X u) = inner ℝ (u:Space 4) (c:Space 4) := by
  by_contra hn
  let U := {v : Dir | (s.D v).det ≠ 0} ∩
    {v | half (p,s.X v) ≠ inner ℝ (v:Space 4) (c:Space 4)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hc := s.localMap.differential.cf v hv.1
    have ha : ContinuousAt (fun z => half (p,s.X z)) v :=
      (continuousAt_const.dist hc).div_const _
    have hi : ContinuousAt (fun z : Dir => inner ℝ (z:Space 4) (c:Space 4)) v :=
      continuous_subtype_val.continuousAt.inner continuousAt_const
    have hne : {z : ℝ × ℝ | z.1 ≠ z.2} ∈ 𝓝 (half (p,s.X v),inner ℝ (v:Space 4) (c:Space 4)) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hv.2
    exact inter_mem (s.localMap.op.mem_nhds hv.1) ((ha.tendsto.prodMk_nhds hi.tendsto) hne)
  have him := s.localMap.open_image ho inter_subset_left
  have hx := him.mem_nhds (mem_image_of_mem s.X (show u ∈ U from ⟨hu,hn⟩))
  obtain ⟨_,⟨v,hv,rfl⟩,hy⟩ := (mem_closure_iff_nhds.mp (hd (s.X u))) _ hx
  exact hv.2 ((ht _ hy (s.at_endpoint v hv.1)).trans (s.shot v hv.1).1)

variable [IsRiemannianManifold I M]

theorem CoveredScan.local_estimate (s : CoveredScan c C b p) (hc : ∀ x, ConvexForm (C x))
    {u : Dir} (hu : (s.D u).det ≠ 0) :
    1 + s.d (s.X u) ≤ 2 / |(s.D u).det| ∧
      (1 + s.d (s.X u) = 2 / |(s.D u).det| →
        half (p,s.X u) = b (p,s.X u) ∧ s.J u = (2 * half (p,s.X u))^3) := by
  obtain ⟨w⟩ := s.measured u hu
  obtain ⟨ht,hb,hm,F,hr,hj,_⟩ := w.exit
  apply Four.local_estimate (j:=s.J u) (hc _) w.jet ht hb hm (abs_pos.mpr hu) rfl
  rw [hj,F.jac_det]
  have hl : 0 < 2*half (p,s.X u) := by positivity
  exact mul_le_of_le_one_right (pow_pos hl 3).le (F.density_le hr ⟨hl.le,le_rfl⟩)

end BoundaryArea.Four
end

noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}
    [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

omit [IsManifold I 1 M] in
theorem CoveredScan.direct (s : CoveredScan c C b p) (hc : ∀ x, ConvexForm (C x))
    [IsFiniteMeasure (surface (I.boundary M))]
    (a : Smoothing (surface (I.boundary M)) 3 s.d) :
    (surface (I.boundary M)).real univ ≤ 2 * (directions 3 c).real univ ∧
    ((surface (I.boundary M)).real univ = 2 * (directions 3 c).real univ →
      (∀ᵐ x ∂surface (I.boundary M), half (p,x) = b (p,x)) ∧
      ∀ᵐ u ∂directions 3 c, (s.D u).det ≠ 0 ∧ s.J u = (2*half (p,s.X u))^3) := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : Nonempty Dir := ⟨c⟩
  obtain ⟨q,hq,eq⟩ := s.localMap.inverse_weight
  have hf : surface (I.boundary M) =
      Measure.map s.X ((directions 3 c).withDensity (jacWeight s.D)) :=
    s.localMap.formula (m:=3) (by simp [Space]) (facing_open c).measurableSet s.inward s.full
  obtain ⟨hi,hu,he⟩ := MetricVolume.reciprocal s.localMap.mx s.localMap.mw
    s.localMap.zero s.localMap.pos hf hq eq
  have hm : ∀ᵐ x ∂surface (I.boundary M), 1+s.d x+0 ≤ q x := by
    filter_upwards [s.full] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    rw [add_zero,eq u hu]
    exact (s.local_estimate hc hu).1
  obtain ⟨_,_,_,area,heq⟩ := balance (c:=fun _ => 0) a hi
    measurable_const.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl) hm hu
  refine ⟨area,fun ha => ?_⟩
  obtain ⟨h₁,_,_,h₂⟩ := heq ha
  constructor
  · filter_upwards [s.full,h₂] with x hx hx'
    obtain ⟨u,hu,rfl⟩ := hx
    exact ((s.local_estimate hc hu).2 (hx'.trans (eq u hu))).1
  · filter_upwards [he h₁ _ h₂] with u hu
    exact ⟨hu.1,((s.local_estimate hc hu.1).2 (hu.2.trans (eq u hu.1))).2⟩

theorem covered_scan_pole [IsFiniteMeasure (surface (I.boundary M))]
    (hs : ShortCharts (I.interior M)) (hc : ∀ x, ConvexForm (C x))
    (s : ∀ p, CoveredScan c C b p)
    (hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p)
    (a : ∀ p, HasChart p → Smoothing (surface (I.boundary M)) 3 (s p).d)
    (he : (surface (I.boundary M)).real univ = 2 * (directions 3 c).real univ) :
    Round (I.interior M) (c:Space 4) := by
  haveI := dim_four
  haveI : NeZero (surface (I.boundary M)) := ⟨by
    intro h₀
    have hp := angle_positive c
    rw [← he,h₀] at hp
    simp at hp⟩
  have h := fun p hp => ((s p).direct hc (a p hp)).2 he
  obtain ⟨p,hp,T,hd,ht⟩ := dense_angle (μ:=surface (I.boundary M)) (b:=b) hg fun p hq => (h p hq).1
  let f := (s p).flow.fan hs (Angle.unit c)
  apply f.round _ ((s p).flow.charts hs (Angle.unit c))
  apply f.all_good (fun u : Dir => (u:Space 4)) (dir_support (m:=3) c)
  filter_upwards [(h p hp).2] with u hu
  obtain ⟨w⟩ := (s p).measured u hu.1
  exact w.good c hs ((s p).extend_angle hd ht u hu.1) hu.2

theorem covered_scan_area4 {ι : Type*} [Countable ι]
    (e : Parametrization (I.boundary M) 3 ι) [Nonempty (I.boundary M)] (hs : ShortCharts (I.interior M))
    (hc : ∀ x, ConvexForm (C x))
    (s : ∀ p, CoveredScan c C b p)
    (a : ∀ p, HasChart p → Weak.LocalApprox p (s p).d) :
    let A := (μH[(3:ℝ)] (I.boundary M)).toReal
    let areaSphere := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 4) 1) := by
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
    filter_upwards [(s z).full] with x hx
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
  have hareaSphere : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  have hi : Round (I.interior M) (c:Space 4) ↔ RoundAt (I.interior M) (0:Space 4) 1 := by
    simpa using round_scale (c := (c:Space 4)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.trans_eq hareaSphere),?_,?_⟩
  · intro he
    exact hi.mp (covered_scan_pole hs hc s hg f (ha.trans (he.trans hareaSphere.symm)))
  · intro h
    have he := (hi.mpr h).hausdorff 3
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he

end BoundaryArea.Four
end
