import BoundaryArea.CenteredDifferential
import BoundaryArea.ChartChange
import BoundaryArea.ExpPolar

/-! 内点处在任一坐标表示中检验等距微分，即可取得刚性定理所需的正规图。 -/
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
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]



theorem pull_chart {B : E → E} {z : E} {g : E → Form E}
    (hy : B z ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm (B z) ∈ I.interior M)
    (hd : ContDiffAt ℝ 1 B z)
    (he : EqOn g (metricIn I p) (range I))
    (hh : ∀ a b, pulledMetric g B z a b = inner ℝ a b) :
    ChartDifferential ((extChartAt I p).symm ∘ B) z := by
  let q := (extChartAt I p).symm (B z)
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hx : extChartAt I p q = B z := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  haveI : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  have hs := chart_pulls hp hq hn
  have ht := (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  rw [hx] at hs ht hn
  have ht' : HasStrictFDerivAt T (fderiv ℝ T (B z)) (B z) :=
    ht.hasStrictFDerivAt (by norm_num)
  apply centered_differential (F:=(extChartAt I p).symm ∘ B) (z:=z) hi (ht'.comp z (hd.hasStrictFDerivAt (by norm_num)))
  intro v
  have h := hh v v
  unfold pulledMetric at h
  rw [he (interior_subset hn),hs.self_of_nhds] at h
  exact h

end BoundaryArea.LC
