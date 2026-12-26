import BoundaryArea.ShortChord
import BoundaryArea.DiskMin

/-! 接触点正规坐标中的割角论证。只用以该点为中心的一张正规图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}


namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

include d in
theorem strict_corner {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, a ≠ p → b ≠ p → dist a b < dist a p + dist p b := by
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp (d.minimizing he hr hx hb)
  refine ⟨U,hU,?_⟩
  intro a ha b hb' hap hbp
  let φ := extChartAt I p
  let x := φ p
  let v := d.e.symm (φ a)
  let w := d.e.symm (φ b)
  obtain ⟨hv,hv',hm,he₁,ht⟩ := hu a ha hap
  obtain ⟨hw,hw',hn,he₂,hs⟩ := hu b hb' hbp
  have ha₀ : 0 < dist p a := dist_pos.mpr hap.symm
  have hb₀ : 0 < dist p b := dist_pos.mpr hbp.symm
  have ha' : g x v v = (dist p a)^2 := by
    rw [he₁,Real.sq_sqrt (d.metric.pos.nonneg _)]
  have hb'' : g x w w = (dist p b)^2 := by
    rw [he₂,Real.sq_sqrt (d.metric.pos.nonneg _)]
  have hgap := inward_gap d.metric.pos hv' hw' ha₀ hb₀ ha' hb''
  let D := g x (w-v) (w-v)
  have hD : 0 ≤ D := d.metric.pos.nonneg _
  have hlt : Real.sqrt D < dist p a + dist p b :=
    (Real.sqrt_lt (hD) (add_pos ha₀ hb₀).le).mpr hgap
  obtain ⟨R,hR,hR'⟩ := exists_between hlt
  have hp := (Real.sqrt_nonneg _).trans_lt hR
  have h₁ : D < R^2 := (Real.sqrt_lt hD hp.le).mp hR
  have hA : HasDerivAt (radial d.e v) v 0 := by
    have hd := (hv 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
    exact hd.congr_deriv (d.begins v).2
  have hB : HasDerivAt (radial d.e w) w 0 := by
    have hd := (hw 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
    exact hd.congr_deriv (d.begins w).2
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
    exact ⟨extChartAt_target_subset_range (I:=I) p (hm (Ioc_subset_Icc_self h)),
      extChartAt_target_subset_range (I:=I) p (hn (Ioc_subset_Icc_self h))⟩
  have H' := chord_bound he d.metric.smooth.continuousAt hA hB
    (d.begins v).1 (d.begins w).1 H hp h₁
  obtain ⟨t,ht',hc⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and H').exists
  have h₀ := Ioc_subset_Icc_self ht'
  have hd := dist_triangle a (φ.symm (radial d.e v t)) b
  have hd' := dist_triangle (φ.symm (radial d.e v t)) (φ.symm (radial d.e w t)) b
  have he' := ht t h₀
  rw [dist_comm _ a] at he'
  rw [dist_comm a p]
  linarith only [hd,hd',he',hs t h₀,hc,mul_lt_mul_of_pos_left hR' ht'.1]

end NormalDisk
end BoundaryArea.LC
