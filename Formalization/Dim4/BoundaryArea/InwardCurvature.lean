import BoundaryArea.ChartCurvature
import BoundaryArea.BoundaryLaunch

/-! 在同一段上获得真实曲线、延拓图中的列和曲率表示，端点零也保留张量恒等式。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]

namespace InwardFlow
variable {p : (𝓡∂ 4).boundary M} {w : TangentSpace (𝓡∂ 4) (p:M)} (d : InwardFlow p w)


def point (t : ℝ) := track d.Φ (base p) (vector (p:=p) w) t

theorem regular_metric : ∀ᶠ t in 𝓝 (0:ℝ), MetricAt d.G (d.point t) := by
  have hh : MetricAt d.G (d.point 0) := by
    unfold point
    rw [d.launched.origin]
    exact d.launched.metric
  exact d.launched.track_smooth.1.continuousAt.eventually hh.eventually

theorem fixed_columns : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin 3,
    Column d.G (d.point t) d.J (d.K t) t j :=
  d.launched.columns (by simp [Space])

variable [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
    (fun y : M => TangentSpace (𝓡∂ 4) y)]

theorem represents : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
    (ofMetric (𝓡∂ 4) M).represents (d.path t) (d.K t) := by
  filter_upwards [d.entered,d.regular_metric,d.launched.frame] with t ht hg ho
  intro h
  have htar : d.point t ∈ (extChartAt (𝓡∂ 4) (p:M)).target := by
    rcases h.eq_or_lt with h|h
    · subst t
      unfold point
      rw [d.launched.origin]
      exact (extChartAt (𝓡∂ 4) (p:M)).map_source (mem_extChartAt_source _)
    exact (ht h).1
  exact chart_represents d.agree htar hg ho

theorem nonnegative (hr : RicciSign (𝓡∂ 4) M) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → 0 ≤ (d.K t).trace := by
  filter_upwards [d.represents] with t ht
  exact fun h => Curvature.trace hr (ht h)

end InwardFlow
end BoundaryArea.LC
