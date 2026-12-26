import BoundaryArea.RaysNear
import BoundaryArea.DiskMap

/-! 一个闭速度球上的共同控制。定义域只由半径和端点的半空间约束给出。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} (d : NormalDisk g (extChartAt I (p:M) (p:M))) (L : E ≃L[ℝ] E)

def domain (r : ℝ) := closedBall (0:E) r ∩ d.map L ⁻¹' range I

structure Radius (h : E →L[ℝ] ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ∀ z ∈ closedBall (0:E) r, ContDiffAt ℝ 2 (d.map L) z
  metric_cont : ∀ a b, ContinuousOn (fun y => pulledMetric g (d.map L) y a b) (closedBall 0 r)
  ray : ∀ z ∈ d.domain L r, GoodRay g d.e (L z)
  target : ∀ z ∈ d.domain L r, MapsTo (radial d.e (L z)) (Icc 0 1) (extChartAt I (p:M)).target
  inward : ∀ z ∈ d.domain L r, z ≠ 0 → 0 < h (L z)
  distance : ∀ z ∈ d.domain L r,
    dist (p:M) ((extChartAt I (p:M)).symm (d.map L z)) = ‖z‖
  inverse : ∀ z ∈ closedBall (0:E) r, d.e.symm (d.map L z) = L z

theorem radius (he : EqOn g (metricIn I (p:M)) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I (p:M) (p:M)) = 0)
    (hb : Bent g h (extChartAt I (p:M) (p:M)))
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    ∃ r, d.Radius L h r := by
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  have hv := hl.eventually (d.rays_near he hr hx hb)
  have hi := hl.eventually (eventually_mem_set.mpr (d.e.open_source.mem_nhds d.source))
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff_ball.mp ((d.regular L).and (hv.and hi))
  have hn := closedBall_subset_ball (x:=(0:E)) (half_lt_self hr')
  refine ⟨r/2,half_pos hr',fun z hz => (hh z (hn hz)).1.1,
    fun a b z hz => ((hh z (hn hz)).1.2 a b).continuousWithinAt,?_,?_,?_,?_,?_⟩
  · exact fun z hz => ((hh z (hn hz.1)).2.1 hz.2).1
  · exact fun z hz => ((hh z (hn hz.1)).2.1 hz.2).2.1
  · exact fun z hz he' => ((hh z (hn hz.1)).2.1 hz.2).2.2.1 (by
      intro he₀; exact he' (L.injective (he₀.trans (map_zero L).symm)))
  · intro z hz
    have ht := ((hh z (hn hz.1)).2.1 hz.2).2.2.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at ht
    exact ht
  · exact fun z hz => d.e.left_inv (hh z (hn hz)).2.2

end NormalDisk
end BoundaryArea.LC
