import BoundaryArea.RiemannTensor
import BoundaryArea.MetricExtension
import BoundaryArea.LaunchMatrix

/-! 任一固定图中得到的径向矩阵都是原流形曲率张量的矩阵，包括边界处。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]

theorem chart_represents {p : M} {z v : Space 4} {e : Fin 3 → Space 4}
    {G : Space 4 → Form (Space 4)} (he : EqOn G (metricIn I p) (range I))
    (ht : z ∈ (extChartAt I p).target) (hg : MetricAt G z)
    (ho : Ortho (G z) (Fin.cons v e)) :
    (ofMetric I M).represents ((extChartAt I p).symm z) (sectionMatrix G z v e) := by
  let φ := extChartAt I p
  let y := φ.symm z
  have hp : y ∈ φ.source := φ.map_target ht
  have hr : extChartAt I p y = z := φ.right_inv ht
  have hz : z ∈ range I := by rw [← hr]; exact mem_range_self _
  let a : Fin 4 → TangentSpace I y := fun i => liftAt I p y ((Fin.cons v e : Fin 4 → Space 4) i)
  have hi (u w : Space 4) : inner ℝ (liftAt I p y u) (liftAt I p y w) = G z u w := by
    rw [he hz]
    rfl
  refine ⟨a,orthonormal_iff_ite.mpr ?_,?_⟩
  · intro i j
    exact (hi _ _).trans (ho i j)
  · intro i j
    change G z (tensor G z (e j) v v) (e i) = inner ℝ (operator I y (a 0) (a j.succ)) (a i.succ)
    simp only [a,Fin.cons_zero,Fin.cons_succ]
    rw [operator_riemann,riemann_in_chart hp,hi,hr,curvature_extension he I.uniqueDiffOn hz hg]
    rfl

end BoundaryArea.LC
