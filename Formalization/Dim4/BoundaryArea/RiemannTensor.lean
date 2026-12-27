import BoundaryArea.BoundaryChange

/-! 实际切空间上的 (1,3) 型曲率张量及其坐标无关性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def riemann (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  liftAt I x x (curvatureOn (metricIn I x) (range I) (extChartAt I x x)
    (coframe I x u) (coframe I x v) (coframe I x w))

def riemannTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ (fun u v =>
      { toFun := riemann I x u v
        map_add' := by intro w z; simp only [riemann,map_add]
        map_smul' := by intro a w; simp only [riemann,map_smul,RingHom.id_apply] } :
      TangentSpace I x → TangentSpace I x → TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (by
      intro u v w; apply LinearMap.ext; intro z
      change riemann I x (u+v) w z = riemann I x u w z + riemann I x v w z
      rw [riemann,riemann,riemann,map_add,map_add,add_apply,add_apply,map_add])
    (by
      intro a u v; apply LinearMap.ext; intro z
      change riemann I x (a • u) v z = a • riemann I x u v z
      rw [riemann,riemann,map_smul,map_smul,smul_apply,smul_apply,map_smul])
    (by
      intro u v w; apply LinearMap.ext; intro z
      change riemann I x u (v+w) z = riemann I x u v z + riemann I x u w z
      rw [riemann,riemann,riemann,map_add,map_add,add_apply,map_add])
    (by
      intro a u v; apply LinearMap.ext; intro z
      change riemann I x u (a • v) z = a • riemann I x u v z
      rw [riemann,riemann,map_smul,map_smul,smul_apply,map_smul])

theorem operator_riemann (x : M) (u v : TangentSpace I x) :
    operator I x v u = riemannTensor I x u v v := rfl

end BoundaryArea.LC

namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p x : M}

theorem riemann_in_chart (hp : x ∈ (extChartAt I p).source) (u v w : E) :
    riemannTensor I x (liftAt I p x u) (liftAt I p x v) (liftAt I p x w) =
      liftAt I p x (curvatureOn (metricIn I p) (range I) (extChartAt I p x) u v w) := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hl (a : E) : coframe I x (liftAt I p x a) = tangentCoordChange I p x x a := by
    rw [← lift_change hp hx]
    exact (coframe I x).apply_symm_apply _
  change riemann I x _ _ _ = _
  rw [riemann,hl,hl,hl,curvature_change hp hx,lift_change hp hx]

end BoundaryArea.LC
