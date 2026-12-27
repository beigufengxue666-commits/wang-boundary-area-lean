import BoundaryArea.Polar
import BoundaryArea.Bending
import BoundaryArea.Slices
import BoundaryArea.DirectionJet
import BoundaryArea.OnePole

/-! 一条正则弦。明确区分端点变分、Jacobi 初值方程与曲率符号。
同一 Jacobi 解用于端点面积因子、散度与等号拉回度量。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

abbrev Dir := UnitDir (Space 4)
def half {S : Type*} [MetricSpace S] (y : S × S) := dist y.1 y.2 / 2

structure Shot {p : I.boundary M} (f : Polar (Space 4) p) (x : I.boundary M)
    (θ : Dir) (C D : Mat 3) (b d j : ℝ) where
  v : Variation 3 (2*half (p,x))
  diff : p ≠ x
  positive : 0 < b
  energy : Bending I (p:M) (x:M) v
  ric : ∀ s ∈ Ioo 0 (2*half (p,x)), 0 ≤ (v.K s).trace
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

namespace Shot
variable {p x : I.boundary M} {f : Polar (Space 4) p} {θ : Dir}
    {C D : Mat 3} {b d j : ℝ} (w : Shot f x θ C D b d j)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem length_eq (p x : I.boundary M) : 2*half (p,x) = dist (p:M) (x:M) := by
  change 2*(dist (p:M) (x:M) / 2) = _
  ring

include w

theorem pos : 0 < half (p,x) := div_pos (dist_pos.mpr w.diff) (by norm_num)

theorem upper : b ≤ 1 := by
  have h := w.data.unit
  have hv : 0 ≤ w.data.V ⬝ᵥ w.data.V :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  nlinarith only [h,hv]

theorem terminal : (2*half (p,x)) • (θ:Space 4) ∈ f.toFlow.D := by
  refine ⟨w.retained,?_⟩
  change dist (f.F _) (p:M) = ‖(2*half (p,x)) • (θ:Space 4)‖
  rw [w.finish,norm_smul,Real.norm_eq_abs,Angle.unit,mul_one,length_eq,
    abs_of_nonneg dist_nonneg,dist_comm]

variable [IsRiemannianManifold I M]

theorem regular : ∀ s ∈ Ioc 0 (2*half (p,x)), (w.v.J s).det ≠ 0 :=
  w.v.regular (w.energy.second (length_eq p x)) (w.blocks.regular w.positive w.noncritical)

theorem exit : RegularExit 3 (half (p,x)) b j D := by
  refine ⟨w.pos,w.positive,w.upper,w.v.frame w.regular,w.ric,?_,?_⟩
  · rw [w.v.original_jac]
    exact w.det
  · rw [w.v.original_jac]
    exact w.blocks

theorem jet : BoundaryJet C g4 (half (p,x)) b d :=
  w.data.jet w.regular w.ric w.pos w.positive

theorem flat (h : j = (2*half (p,x))^3) :
    ∀ s ∈ Icc 0 (2*half (p,x)), w.v.A s = 1 := by
  let F := w.v.frame w.regular
  have ht := w.pos
  have hl : 0 < 2*half (p,x) := by positivity
  have hd : F.density (2*half (p,x)) = 1 := by
    have he : j = (F.jac (2*half (p,x))).det := by
      unfold F
      rw [w.v.original_jac]
      exact w.det
    rw [F.jac_det] at he
    apply mul_left_cancel₀ (pow_pos hl 3).ne'
    rw [mul_one,← he,h]
  exact fun _ hs => F.matrix_rigid w.ric hd hs

variable [IsManifold I 1 M] [CompactSpace M]
theorem good (c : Dir) (hs : ShortCharts (I.interior M))
    (he : half (p,x) = inner ℝ (θ:Space 4) (c:Space 4))
    (hj : j = (2*half (p,x))^3) : (f.fan hs (Angle.unit c)).Good θ := by
  have ht : tip (c:Space 4) (θ:Space 4) = (2*half (p,x)) • (θ:Space 4) := by rw [tip,← he]
  change f.F (tip (c:Space 4) (θ:Space 4)) ∉ I.interior M ∧
    ∀ u ∈ Icc (0:ℝ) 1, u • tip (c:Space 4) (θ:Space 4) ∈ f.toFlow.D ∩ f.K
  rw [ht,w.finish]
  constructor
  · change (x:M) ∈ (I.interior M)ᶜ
    rw [ModelWithCorners.compl_interior]
    exact x.property
  intro u hu
  have hmem := f.toFlow.star_D w.terminal hu
  refine ⟨hmem,hmem,?_⟩
  intro a b'
  have hl : 0 ≤ 2*half (p,x) := by rw [length_eq]; exact dist_nonneg
  have hu' : u*(2*half (p,x)) ∈ Icc 0 (2*half (p,x)) :=
    ⟨mul_nonneg hu.1 hl,mul_le_of_le_one_left hl hu.2⟩
  rw [smul_smul,w.metric _ hu',w.flat hj _ hu',one_mulVec,one_mulVec,sub_self,add_zero]

end Shot
end BoundaryArea.Four
