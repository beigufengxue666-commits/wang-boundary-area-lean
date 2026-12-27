import BoundaryArea.Shot
import BoundaryArea.ChangeOfArea

/-! 固定极点。仅保留正则极小端点的导数 D，其余点置零。
由正交坐标微分和割迹证明构造 Rays，不输入坐标测度或推前公式。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {ι P : Type*} [TopologicalSpace P]

abbrev surface (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S] := (μH[((3:ℕ):ℝ)] : Measure S)

def jacWeight (D : Dir → Mat 3) (u : Dir) := ENNReal.ofReal |(D u).det|

structure Scan (P : Type*) [TopologicalSpace P] (c : Dir)
    (e : Parametrization (I.boundary M) 3 ι) (C : I.boundary M → Mat 3)
    (b : I.boundary M × I.boundary M → ℝ) (p : I.boundary M) where
  flow : Polar (Space 4) p
  X : Dir → I.boundary M
  D : Dir → Mat 3
  d : I.boundary M → ℝ
  localMap : MetricVolume.RegularMap (Space 3) X (fun u => |(D u).det|) {u | (D u).det ≠ 0}
  inward : {u | (D u).det ≠ 0} ⊆ facing c
  slices : Slices P e p (X '' {u | (D u).det ≠ 0})
  shot : ∀ u, (D u).det ≠ 0 →
    b (X u,p) = inner ℝ (u:Space 4) (c:Space 4) ∧
    ∃ j, Nonempty (Shot flow (X u) u (C (X u)) (D u) (b (p,X u)) (d (X u)) j)

namespace Scan
variable {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}
    (s : Scan P c e C b p)

def J (u : Dir) := |(s.D u).det| * b (p,s.X u)

theorem active {u : Dir} (h : s.J u ≠ 0) : (s.D u).det ≠ 0 := by
  intro h₀
  exact h (by simp [J,h₀])

variable [IsRiemannianManifold I M]

theorem measured (u : Dir) (h : (s.D u).det ≠ 0) :
    Nonempty (Shot s.flow (s.X u) u (C (s.X u)) (s.D u) (b (p,s.X u)) (s.d (s.X u)) (s.J u)) := by
  obtain ⟨j,⟨w⟩⟩ := (s.shot u h).2
  have he : s.J u = j := (eq_div_iff w.positive.ne').mp w.exit.det
  rw [he]
  exact ⟨w⟩

theorem weight : jacWeight s.D = areaWeight s.X s.J (sectionAt b p) := by
  ext u
  by_cases h : (s.D u).det = 0
  · simp [jacWeight,J,areaWeight,h]
  obtain ⟨w⟩ := s.measured u h
  exact congrArg ENNReal.ofReal w.exit.det

variable [MeasurableSpace M] [BorelSpace M] [Countable ι] [T2Space P]

theorem jets : ∀ᵐ x ∂surface (I.boundary M),
    BoundaryJet (C x) g4 (half (p,x)) (b (p,x)) (s.d x) := by
  filter_upwards [s.slices.full (by norm_num)] with x hx
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨w⟩ := s.measured u hu
  exact w.jet

variable [SecondCountableTopology M]
theorem formula :
    surface (I.boundary M) =
      Measure.map s.X ((directions 3 c).withDensity (areaWeight s.X s.J (sectionAt b p))) := by
  rw [← s.weight]
  exact s.localMap.formula (m:=3) (by simp [Space]) (facing_open c).measurableSet
    s.inward (s.slices.full (by norm_num))

def rays (hb : Measurable b) :
    Rays (directions 3 c) (surface (I.boundary M)) 3 (sectionAt half p) (sectionAt b p) where
  X := s.X
  J := s.J
  mx := s.localMap.mx
  mt := (continuous_const.dist continuous_id).measurable.div_const _
  mb := hb.comp (measurable_const.prodMk measurable_id)
  mj := s.localMap.mw.mul (hb.comp (measurable_const.prodMk s.localMap.mx))
  areaFormula := s.formula
  rays := by
    refine Eventually.of_forall fun u => ?_
    by_cases h : s.J u = 0
    · exact Or.inl h
    obtain ⟨w⟩ := s.measured u (s.active h)
    obtain ⟨ht,hb₁,hb₂,F,hr,hj,_⟩ := w.exit
    exact Or.inr ⟨ht,hb₁,hb₂,F,hr,hj⟩

end Scan
end BoundaryArea.Four
