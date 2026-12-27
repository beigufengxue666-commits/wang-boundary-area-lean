import BoundaryArea.WallMetric
import BoundaryArea.BundleOrder
import BoundaryArea.StandardFour
import BoundaryArea.MetricInterior

/-! 原度量在半空间外的局部有限阶延拓。联络与曲率在边界处也一致。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {G g : E → Form E} {S : Set E}

theorem gamma_extension (he : EqOn G g S) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : MetricAt G x) :
    gammaOn g S x = gamma G x := by
  have hh := (hd.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    (s:=S)
  have hk := (hh.congr' he.symm hx).fderivWithin (hu _ hx)
  rw [gammaOn,← he hx,hk,gamma]

theorem curvature_extension [FiniteDimensional ℝ E]
    (he : EqOn G g S) (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (hd : MetricAt G x) :
    curvatureOn g S x = curvatureForm (gamma G x) (fderiv ℝ (gamma G) x) := by
  have hh := (hd.regular.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt (s:=S)
  have hk : gammaOn g S =ᶠ[𝓝[S] x] gamma G := by
    filter_upwards [self_mem_nhdsWithin,hd.eventually.filter_mono nhdsWithin_le_nhds]
      with y hy hm
    exact gamma_extension he hu hy hm
  rw [curvatureOn,gamma_extension he hu hx hd,hk.fderivWithin_eq_of_mem (𝕜:=ℝ) hx,
    hh.fderivWithin (hu _ hx)]

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 1 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]

theorem chart_extension {k : ℕ} (hk : 2 ≤ k)
    [IsContMDiffRiemannianBundle (𝓡∂ 4) k (Space 4) (fun y : M => TangentSpace (𝓡∂ 4) y)]
    (p : (𝓡∂ 4).boundary M) :
    let x := extChartAt (𝓡∂ 4) (p:M) (p:M)
    ∃ G : Space 4 → Form (Space 4),
      EqOn G (metricIn (𝓡∂ 4) (p:M)) (range (𝓡∂ 4)) ∧
      ContDiffAt ℝ k G x ∧ MetricAt G x := by
  let b := EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hb : height4.h b = 1 := by
    change EuclideanSpace.single (0:Fin 4) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  exact Wall.metric_extension hk (𝓡∂ 4).uniqueDiffOn (h:=height4.h) height4.model hb
    (height4.zero_height p) (metricIn_order (𝓡∂ 4) (k:=k) (p:M)) (positive_in (𝓡∂ 4) (p:M))

end BoundaryArea.LC
