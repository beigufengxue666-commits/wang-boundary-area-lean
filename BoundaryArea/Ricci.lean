import BoundaryArea.Shot

/-! 以切空间上的径向曲率算子 R(·,u)u 描述 Ricci 符号。
R 仍需从度量构造。径向分量为零，故横向迹等于全迹。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

structure Curvature (I : ModelWithCorners ℝ (Space 4) H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] where
  R : ∀ z : M, TangentSpace I z → TangentSpace I z →ₗ[ℝ] TangentSpace I z
  radial : ∀ z u, R z u u = 0

def Curvature.nonnegative (R : Curvature I M) : Prop :=
  ∀ z : M, ∀ u : TangentSpace I z, ∀ e : Fin 4 → TangentSpace I z, Orthonormal ℝ e →
    0 ≤ ∑ i, inner ℝ (R.R z u (e i)) (e i)

def Curvature.represents (R : Curvature I M) (z : M) (K : Mat 3) : Prop :=
  ∃ e : Fin 4 → TangentSpace I z, Orthonormal ℝ e ∧
    ∀ i j : Fin 3, K i j = inner ℝ (R.R z (e 0) (e j.succ)) (e i.succ)

theorem Curvature.trace {R : Curvature I M} (h : R.nonnegative) {z : M} {K : Mat 3}
    (hr : R.represents z K) : 0 ≤ K.trace := by
  obtain ⟨e,he,hk⟩ := hr
  have ht := h z (e 0) e he
  rw [Fin.sum_univ_succ,R.radial,inner_zero_left,zero_add] at ht
  simpa only [Matrix.trace,Matrix.diag_apply,hk] using ht

structure Ray (R : Curvature I M) {p : I.boundary M} (f : Polar (Space 4) p) (x : I.boundary M)
    (θ : Dir) (C D : Mat 3) (b d j : ℝ) where
  v : Variation 3 (2*half (p,x))
  diff : p ≠ x
  positive : 0 < b
  energy : Bending I (p:M) (x:M) v
  blocks : ExitBlocks b (v.J (2*half (p,x))) D
  noncritical : D.det ≠ 0
  det : j = (v.J (2*half (p,x))).det
  data : DirectionJet v C b d
  retained : (2*half (p,x)) • (θ:Space 4) ∈ f.T
  finish : f.F ((2*half (p,x)) • (θ:Space 4)) = (x:M)
  transverse : Space 4 → Coeff 3
  metric : ∀ s ∈ Icc 0 (2*half (p,x)), ∀ a b' : Space 4,
    f.G (s • (θ:Space 4)) a b' = inner ℝ a b' +
      ((v.A s *ᵥ transverse a) ⬝ᵥ (v.A s *ᵥ transverse b') - transverse a ⬝ᵥ transverse b')
  curvature : ∀ s ∈ Ioo 0 (2*half (p,x)),
    R.represents (f.F (s • (θ:Space 4))) (v.K s)

def Ray.toShot {R : Curvature I M} {p x : I.boundary M} {f : Polar (Space 4) p}
    {θ : Dir} {C D : Mat 3} {b d j : ℝ} (w : Ray R f x θ C D b d j) (hr : R.nonnegative) :
    Shot f x θ C D b d j where
  v := w.v
  diff := w.diff
  positive := w.positive
  energy := w.energy
  ric := fun s hs => Curvature.trace hr (w.curvature s hs)
  blocks := w.blocks
  noncritical := w.noncritical
  det := w.det
  data := w.data
  retained := w.retained
  finish := w.finish
  transverse := w.transverse
  metric := w.metric

end BoundaryArea.Four
