import BoundaryArea.NormalDisk
import BoundaryArea.ExpPolar

/-! 正交识别后统一处理指数映射的微分与拉回度量。 -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC.NormalDisk
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → Form E} {x : E} (d : NormalDisk g x) (L : E ≃L[ℝ] E)

def map := d.e ∘ (L : E →L[ℝ] E)

theorem zero : d.map L 0 = x := by
  change d.e (L 0) = x
  rw [map_zero,d.germ.origin]

theorem strict [FiniteDimensional ℝ E] : HasStrictFDerivAt (d.map L) (L : E →L[ℝ] E) 0 := by
  have hd : HasStrictFDerivAt d.e (ContinuousLinearMap.id ℝ E) (L 0) := by
    rw [map_zero]
    have hs := d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
    rw [← hs.fderiv]
    exact d.smooth.hasStrictFDerivAt (by norm_num)
  exact hd.comp _ (L : E →L[ℝ] E).hasStrictFDerivAt

theorem regular :
    ∀ᶠ z in 𝓝 (0:E), ContDiffAt ℝ 2 (d.map L) z ∧
      ∀ a b, ContinuousAt (fun y => pulledMetric g (d.map L) y a b) z := by
  have ha : ContDiffAt ℝ 2 (d.map L) 0 :=
    (show ContDiffAt ℝ 2 d.e (L 0) by rw [map_zero]; exact d.smooth).comp 0 L.contDiff.contDiffAt
  have ht : Tendsto (d.map L) (𝓝 0) (𝓝 x) := by
    simpa only [d.zero L] using ha.continuousAt.tendsto
  filter_upwards [ha.eventually (by simp),ht.eventually (d.metric.smooth.eventually (by simp))]
    with z hz hg
  refine ⟨hz,fun a b => ?_⟩
  have hD := (hz.fderiv_right (m:=1) (by norm_num)).continuousAt
  exact ((hg.continuousAt.comp hz.continuousAt).clm_apply
    (hD.clm_apply continuousAt_const)).clm_apply (hD.clm_apply continuousAt_const)

end BoundaryArea.LC.NormalDisk
