import BoundaryArea.LogSegment
import BoundaryArea.UnitSegment
import BoundaryArea.NoExtension

/-! 任意从边界出发的非退化最短路都有严格内向的单位初速度。 -/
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


theorem start_ray {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hd : ContDiffAt ℝ 3 g (extChartAt I p p))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) : ∃ r : ℝ, 0 < r ∧ ∀ L ∈ Ioc 0 r, ∀ γ : ℝ → M, UnitSegment γ L → γ 0 = p →
    ∃ w, g (extChartAt I p p) w w = 1 ∧ 0 < h w ∧
      ∀ t ∈ Icc 0 L, γ t ∈ (extChartAt I p).source ∧
        extChartAt I p (γ t) = d.e (t • w) := by
  let φ := extChartAt I p
  have hg := d.minimizing he hr hx hb
  have hdist : ∀ᶠ q in 𝓝 p, let v := d.e.symm (φ q);
      dist p q = Real.sqrt (g (φ p) v v) := by
    filter_upwards [hg] with q hq
    dsimp only
    by_cases ht : q = p
    · subst q
      unfold φ
      rw [d.center,map_zero,Real.sqrt_zero,dist_self]
    exact (hq ht).2.2.2.1
  obtain ⟨R,hR,hseg⟩ := d.log_segment he hd hdist
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp hg
  refine ⟨min R (δ/2),lt_min hR (half_pos hδ),?_⟩
  intro s hs γ hc h₀
  have h₂ : s ≤ R := hs.2.trans (min_le_left _ _)
  obtain ⟨w,hw,ha⟩ := hseg s ⟨hs.1,h₂⟩ γ h₀ hc
  have ht : dist (γ s) p = s := by
    rw [← h₀,hc s ⟨hs.1.le,le_rfl⟩ 0 ⟨le_rfl,hs.1.le⟩,sub_zero,abs_of_pos hs.1]
  have hy : γ s ∈ ball p δ := by
    rw [mem_ball,ht]
    exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hδ)
  have hv := (hh _ hy (dist_pos.mp (hs.1.trans_eq ht.symm))).2.1
  rw [(ha s ⟨hs.1.le,le_rfl⟩).2.2,map_smul,smul_eq_mul] at hv
  exact ⟨w,hw,pos_of_mul_pos_right hv hs.1.le,fun t h => ⟨(ha t h).1,(ha t h).2.1⟩⟩

end NormalDisk
end BoundaryArea.LC
