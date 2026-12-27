import BoundaryArea.BoundaryCover
import BoundaryArea.PullCurvature

/-! 两张实际的切丛坐标图上的度量拉回等式。相对导数版本也适用于边界。 -/
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
open Manifold Set Filter Bundle Topology
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {p q x : M}

theorem lift_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (v : E) :
    liftAt I q x (tangentCoordChange I p q x v) = liftAt I p x v := by
  have hp' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hq' : x ∈ (chartAt H q).source := by rwa [← extChartAt_source I]
  unfold liftAt trivAt
  rw [TangentBundle.symmL_trivializationAt_eq_core hq',
    TangentBundle.symmL_trivializationAt_eq_core hp']
  exact tangentCoordChange_comp (I:=I) (w:=p) (x:=q) (y:=x) (z:=x) (v:=v)
    ⟨⟨hp,hq⟩,mem_extChartAt_source x⟩

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem metric_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (u v : E) :
    metricIn I p (extChartAt I p x) u v =
      metricIn I q (extChartAt I q x)
        (tangentCoordChange I p q x u) (tangentCoordChange I p q x v) := by
  rw [metricIn,metricIn,(extChartAt I p).left_inv hp,(extChartAt I q).left_inv hq,
    metricAtPoint_apply,metricAtPoint_apply,lift_change hp hq,lift_change hp hq]

theorem relative_pulls (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    ∀ᶠ y in 𝓝[range I] (extChartAt I p x), ∀ u v, metricIn I p y u v =
      metricIn I q (T y) (fderivWithin ℝ T (range I) y u) (fderivWithin ℝ T (range I) y v) := by
  dsimp only
  have ht := extChartAt_target_mem_nhdsWithin' hp
  have ho : (extChartAt I q).source ∈ 𝓝 x := (extChartAt_source_mem_nhds' hq)
  have hc : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  filter_upwards [ht,hc ho] with y hy hz
  intro u v
  have he := metric_change ((extChartAt I p).map_target hy)
    (show (extChartAt I p).symm y ∈ (extChartAt I q).source from hz) u v
  rw [tangentCoordChange_def,(extChartAt I p).right_inv hy] at he
  exact he

theorem chart_pulls (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : extChartAt I p x ∈ interior (range I)) :
    Pulls (extChartAt I q ∘ (extChartAt I p).symm) (metricIn I p) (metricIn I q)
      (extChartAt I p x) := by
  have h := relative_pulls hp hq
  dsimp only at h
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at h
  unfold Pulls
  filter_upwards [h,isOpen_interior.mem_nhds hi] with y hy hiy
  intro u v
  have hn := mem_interior_iff_mem_nhds.mp hiy
  simpa only [partialD,fderivWithin_of_mem_nhds hn] using hy u v

end BoundaryArea.LC
