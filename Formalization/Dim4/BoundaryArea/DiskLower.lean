import BoundaryArea.GaugePath
import BoundaryArea.NormalDisk

/-! 把高斯引理的微分估计积分，再让正则化参数趋于零。 -/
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

theorem distance_lower (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q); Real.sqrt (g (extChartAt I p p) v v) ≤ dist p q := by
  let x := extChartAt I p p
  let A := fun ε => softNorm (g x) d.e.symm ε
  let D := {q | ∀ ε : ℝ, 0 < ε → ContDiffAt ℝ 1 (A ε) (extChartAt I p q) ∧
    ∀ b, (fderiv ℝ (A ε) (extChartAt I p q) b)^2 ≤
      metricIn I p (extChartAt I p q) b b}
  have hD : D ∈ 𝓝 p := by
    have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
    filter_upwards [ht.eventually d.gradient] with q hq
    intro ε hε
    have hh := hq ε hε
    rw [he (show extChartAt I p q ∈ range I from mem_range_self _)] at hh
    exact hh
  filter_upwards [gauges_near (I:=I) hD] with q hq
  let v := d.e.symm (extChartAt I p q)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Real.sqrt (g x v v + ε) - Real.sqrt ε ≤ dist p q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : Gauge I p D (A ε) := fun _ h => h ε hε
    have hv := hq _ hu
    change Real.sqrt (g x v v + ε) - Real.sqrt (g x (d.e.symm x) (d.e.symm x) + ε) ≤ _ at hv
    have hz : d.e.symm x = 0 := d.center
    simpa only [hz,map_zero,ContinuousLinearMap.zero_apply,zero_add] using hv
  have ht : Continuous (fun ε => Real.sqrt (g x v v + ε) - Real.sqrt ε) :=
    (continuous_const.add continuous_id).sqrt.sub continuous_id.sqrt
  have hl := le_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) hh
  simpa only [add_zero,Real.sqrt_zero,sub_zero] using hl

end NormalDisk
end BoundaryArea.LC
