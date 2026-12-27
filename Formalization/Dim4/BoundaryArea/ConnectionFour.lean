import BoundaryArea.Columns
import BoundaryArea.MetricTests

/-! # 四维面积与等号刚性的坐标变分版本
没有自由曲率张量。矩阵的微分方程、对称性和能量二阶公式在此之前证明。
此处仍需测地线族、平行标架、试验曲线以及全局几何数据。 -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Manifold Bundle Matrix
open scoped Manifold
namespace BoundaryArea.Four
open Intrinsic Rigidity Radial Angle LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]
    {ι P : Type*} [TopologicalSpace P]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

structure MetricRay {p : I.boundary M} (f : Polar (Space 4) p) (x : I.boundary M)
    (θ : Dir) (C D : Mat 3) (b d j : ℝ) where
  cols : Columns I (fun s => f.F (s • (θ:Space 4))) (2*half (p,x))
  diff : p ≠ x
  positive : 0 < b
  tests : Tests I (fun s => f.F (s • (θ:Space 4))) (p:M) (x:M) cols.variation
  blocks : ExitBlocks b (cols.J (2*half (p,x))) D
  noncritical : D.det ≠ 0
  det : j = (cols.J (2*half (p,x))).det
  data : DirectionJet cols.variation C b d
  retained : (2*half (p,x)) • (θ:Space 4) ∈ f.T
  finish : f.F ((2*half (p,x)) • (θ:Space 4)) = (x:M)
  transverse : Space 4 → Coeff 3
  metric : ∀ s ∈ Icc 0 (2*half (p,x)), ∀ a b' : Space 4,
    f.G (s • (θ:Space 4)) a b' = inner ℝ a b' +
      ((cols.variation.A s *ᵥ transverse a) ⬝ᵥ (cols.variation.A s *ᵥ transverse b') - transverse a ⬝ᵥ transverse b')

def MetricRay.toRay {x : I.boundary M} {f : Polar (Space 4) p}
    {θ : Dir} {C D : Mat 3} {b d j : ℝ} (w : MetricRay f x θ C D b d j) :
    Ray (ofMetric I M) f x θ C D b d j where
  v := w.cols.variation
  diff := w.diff
  positive := w.positive
  energy := w.tests.bending w.cols.inside
  blocks := w.blocks
  noncritical := w.noncritical
  det := w.det
  data := w.data
  retained := w.retained
  finish := w.finish
  transverse := w.transverse
  metric := w.metric
  curvature := fun _ hs => w.cols.represents hs

structure MetricPaths (P : Type*) [TopologicalSpace P] (c : Dir)
    (e : Parametrization (I.boundary M) 3 ι) (C : I.boundary M → Mat 3)
    (b : I.boundary M × I.boundary M → ℝ) (p : I.boundary M) where
  flow : Polar (Space 4) p
  X : Dir → I.boundary M
  D : Dir → Mat 3
  d : I.boundary M → ℝ
  localMap : MetricVolume.RegularMap (Space 3) X (fun u => |(D u).det|) {u | (D u).det ≠ 0}
  inward : {u | (D u).det ≠ 0} ⊆ facing c
  slices : Slices P e p (X '' {u | (D u).det ≠ 0})
  reverse : ∀ u, (D u).det ≠ 0 → b (X u,p) = inner ℝ (u:Space 4) (c:Space 4)
  j : Dir → ℝ
  ray : ∀ u, (D u).det ≠ 0 →
    MetricRay flow (X u) u (C (X u)) (D u) (b (p,X u)) (d (X u)) (j u)

def MetricPaths.paths (s : MetricPaths P c e C b p) : Paths (ofMetric I M) P c e C b p where
  flow := s.flow
  X := s.X
  D := s.D
  d := s.d
  localMap := s.localMap
  inward := s.inward
  slices := s.slices
  reverse := s.reverse
  j := s.j
  ray := fun u hu => (s.ray u hu).toRay

variable [MeasurableSpace M] [BorelSpace M] [Countable ι] [T2Space P]
    [IsRiemannianManifold I M] [CompactSpace M] [Nonempty (I.boundary M)]

theorem connection4 (T : Tensor I M) (hr : RicciSign I M) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (s : ∀ p, MetricPaths P c e T.matrix b p) (a : ∀ p, LocalConstruction (s p).paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (I.boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 4) 1) :=
  metric4 T hr hc he (fun p => (s p).paths) a

end BoundaryArea.Four
