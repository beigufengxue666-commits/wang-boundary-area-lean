import BoundaryArea.Scan
import BoundaryArea.Scale

/-! 固定一条射线族，从面积取等恢复所有内向方向并延拓到闭球。 -/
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

theorem dim_four : Fact (Module.finrank ℝ (Space 4) = 3+1) := ⟨by simp [Space]⟩

theorem angle_positive (c : Dir) : 0 < 2*(directions 3 c).real univ := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  have h := dir_support (m:=3) c (c:Space 4) (Angle.unit c)
    (by rw [Angle.self]; norm_num) 1 zero_lt_one
  have hn : 0 < directions 3 c univ := lt_of_lt_of_le h (measure_mono (subset_univ _))
  exact mul_pos (by norm_num) (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _))

theorem Scan.rigid (s : Scan P c e C b p) (hb : Measurable b)
    (hs : ShortCharts (I.interior M))
    (he : ∀ᵐ u ∂directions 3 c, (s.rays hb).Full u ∧
      half (p,s.X u) = inner ℝ (u:Space 4) (c:Space 4)) :
    Round (I.interior M) (c:Space 4) := by
  haveI := dim_four
  let f := s.flow.fan hs (Angle.unit c)
  apply f.round _ (s.flow.charts hs (Angle.unit c))
  apply f.all_good (fun u : Dir => (u:Space 4)) (dir_support (m:=3) c)
  filter_upwards [he] with u hu
  have h : s.J u = (2*half (p,s.X u))^3 := hu.1.2.2.2.1
  have hne : s.J u ≠ 0 := h.trans_ne (pow_pos (mul_pos (by norm_num) hu.1.1) 3).ne'
  obtain ⟨w⟩ := s.measured u (s.active hne)
  exact w.good c hs hu.2 h

theorem total_area (I : ModelWithCorners ℝ (Space 4) H) (M : Type*) [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] :
    (surface (I.boundary M)).real univ = (μH[(3:ℝ)] (I.interior M)ᶜ).toReal := by
  simpa [Measure.real_def,surface] using congrArg ENNReal.toReal (boundary_area (Y:=M) I 3)

end BoundaryArea.Four
