import BoundaryArea.DenseAngle
import BoundaryArea.Reciprocal
import BoundaryArea.PointwiseArea
import BoundaryArea.Four

/-! 直接积分 q(X u) = 2 / |det D(u)|。不需要 b、H 或 J 的可测性。 -/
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

omit [IsManifold I 1 M] in
theorem Scan.direct (s : Scan P c e C b p) (hc : ∀ x, ConvexForm (C x))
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
  have hf := s.formula
  rw [← s.weight] at hf
  obtain ⟨hi,hu,he⟩ := MetricVolume.reciprocal s.localMap.mx s.localMap.mw
    s.localMap.zero s.localMap.pos hf hq eq
  have hm : ∀ᵐ x ∂surface (I.boundary M), 1+s.d x+0 ≤ q x := by
    filter_upwards [s.slices.full (by norm_num)] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    rw [add_zero,eq u hu]
    exact (s.local_estimate hc hu).1
  obtain ⟨_,_,_,area,heq⟩ := balance (c:=fun _ => 0) a hi
    measurable_const.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl) hm hu
  refine ⟨area,fun ha => ?_⟩
  obtain ⟨h₁,_,_,h₂⟩ := heq ha
  constructor
  · filter_upwards [s.slices.full (by norm_num),h₂] with x hx hx'
    obtain ⟨u,hu,rfl⟩ := hx
    exact ((s.local_estimate hc hu).2 (hx'.trans (eq u hu))).1
  · filter_upwards [he h₁ _ h₂] with u hu
    exact ⟨hu.1,((s.local_estimate hc hu.1).2 (hu.2.trans (eq u hu.1))).2⟩

theorem direct_pole [IsFiniteMeasure (surface (I.boundary M))]
    (hs : ShortCharts (I.interior M)) (hc : ∀ x, ConvexForm (C x))
    (s : ∀ p, Scan P c e C b p)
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

end BoundaryArea.Four
