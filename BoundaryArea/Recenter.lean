import BoundaryArea.PushColumn
import BoundaryArea.ChartGeodesic

/-! 中心点在内点时，将固定图上的延拓度量变分转入该点的首选图。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Column.recenter {p : M} {z : E} {g : E → Form E}
    {m : ℕ} {J : ℝ → Mat m} {K : Mat m} {t : ℝ} {j : Fin m}
    (h : Column g z J K t j) (he : EqOn g (metricIn I p) (range I))
    (hg : MetricAt g z) (hy : z ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm z ∈ I.interior M) :
    let q := (extChartAt I p).symm z
    Column (metricIn I q) (extChartAt I q q) J K t j := by
  let q := (extChartAt I p).symm z
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hx : extChartAt I p q = z := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  have hs := chart_pulls hp hq hn
  have ht := (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  have hk := metric_on_chart hq (interior_chart hq hi)
  rw [hx] at hs ht hn
  have hu : Pulls T g (metricIn I q) z := by
    unfold Pulls at hs ⊢
    filter_upwards [hs,mem_interior_iff_mem_nhds.mp hn] with y hy' hr
    rw [he hr]
    exact hy'
  exact h.push hu hg hk ht

end BoundaryArea.LC
