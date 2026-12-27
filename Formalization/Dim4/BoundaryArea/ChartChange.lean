import BoundaryArea.ChartRegular
import BoundaryArea.ActualPull

/-! 在实际的流形图中核对联络和曲率的变换律。 -/
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open Manifold Set Filter Bundle Topology
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem change_smooth (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    ContDiffWithinAt ℝ 3 (extChartAt I q ∘ (extChartAt I p).symm) (range I)
      (extChartAt I p x) := by
  have hv : extChartAt I p x ∈ ((extChartAt I p).symm.trans (extChartAt I q)).source :=
    ⟨(extChartAt I p).map_source hp,by
      change (extChartAt I p).symm (extChartAt I p x) ∈ (extChartAt I q).source
      rwa [(extChartAt I p).left_inv hp]⟩
  exact contDiffWithinAt_ext_coord_change (n:=3) q p hv

theorem connection_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u v : E) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    let z := extChartAt I p x
    fderiv ℝ (fderiv ℝ T) z u v +
        gamma (metricIn I q) (extChartAt I q x)
          (tangentCoordChange I p q x u) (tangentCoordChange I p q x v) =
      tangentCoordChange I p q x (gamma (metricIn I p) z u v) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hp' := interior_chart hp hi
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hp'
  have ha : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hk : MetricAt (metricIn I q) (T z) := by rw [ha]; exact metric_on_chart hq (interior_chart hq hi)
  have ht : ContDiffAt ℝ 2 T z := ((change_smooth hp hq).contDiffAt hn).of_le (by norm_num)
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  have he := (chart_pulls hp hq hp').connection (metric_on_chart hp hp') hk ht u v
  rw [nabla,partialD_twice u v ht] at he
  change fderiv ℝ (fderiv ℝ T) z u v +
    gamma (metricIn I q) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) =
    fderiv ℝ T z (gamma (metricIn I p) z u v) at he
  rw [hd,ha] at he
  exact he

theorem curvature_change_int (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u v w : E) :
    let L := tangentCoordChange I p q x
    curvatureOn (metricIn I q) (range I) (extChartAt I q x) (L u) (L v) (L w) =
      L (curvatureOn (metricIn I p) (range I) (extChartAt I p x) u v w) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hp' := interior_chart hp hi
  have hq' := interior_chart hq hi
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hp'
  have ha : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hk : MetricAt (metricIn I q) (T z) := by rw [ha]; exact metric_on_chart hq hq'
  have ht : ContDiffAt ℝ 3 T z := (change_smooth hp hq).contDiffAt hn
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  have he := (chart_pulls hp hq hp').curvature (metric_on_chart hp hp') hk ht u v w
  change tensor (metricIn I q) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) (fderiv ℝ T z w) =
    fderiv ℝ T z (tensor (metricIn I p) z u v w) at he
  rw [hd,ha] at he
  dsimp only
  rw [curvatureOn_eq (mem_interior_iff_mem_nhds.mp hq'),curvatureOn_eq hn]
  exact he

end BoundaryArea.LC
