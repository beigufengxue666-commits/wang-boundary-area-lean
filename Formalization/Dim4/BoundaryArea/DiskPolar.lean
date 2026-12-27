import BoundaryArea.DiskFlow
import BoundaryArea.PullChart
import BoundaryArea.Polar

/-! 由真实指数映射取得 Polar，度量恒等的内点自动带有刚性证明需要的局部图。 -/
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
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)



variable [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    (he : EqOn g (metricIn I (p:M)) (range I)) (hr : range I = {z | 0 ≤ h z})
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b)

def polar : Polar E p where
  toFlow := a.flow he hr hL
  G := pulledMetric g (d.map L)
  smoothMetric := fun u v => (a.metric_cont u v).mono fun _ hz => hz.1.1
  originChart := by
    refine ⟨d.map L,L,extChartAt I (p:M),d.strict L,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((extChartAt I (p:M)).right_inv (a.at_end hz.1)).symm
  radialChart := by
    intro z hz heq hi
    exact pull_chart (a.at_end hz.1) hi ((a.smooth z hz.1.1).of_le (by norm_num)) he heq

theorem shortest : (a.polar he hr hL).toFlow.D = d.domain L r := by
  refine Set.Subset.antisymm inter_subset_left (fun z hz => ⟨hz,?_⟩)
  change dist ((extChartAt I (p:M)).symm (d.map L z)) (p:M) = ‖z‖
  rw [dist_comm,a.distance z hz]

theorem injective : InjOn (a.polar he hr hL).F (a.polar he hr hL).toFlow.D := by
  rw [a.shortest he hr hL]
  intro x hx y hy heq
  have h₁ := (extChartAt I (p:M)).symm.injOn (a.at_end hx) (a.at_end hy) heq
  exact L.injective ((a.inverse x hx.1).symm.trans
    ((congrArg d.e.symm h₁).trans (a.inverse y hy.1)))

end Radius
end NormalDisk
end BoundaryArea.LC
