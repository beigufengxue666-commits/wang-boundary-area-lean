import BoundaryArea.DiskBall

/-! 缩小速度球后，指数映射的像恰好是同半径的闭距离球。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)
include a


theorem shrink {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : d.Radius L h s := by
  have hi := closedBall_subset_closedBall (x:=(0:E)) hsr
  have hj : d.domain L s ⊆ d.domain L r := fun _ hz => ⟨hi hz.1,hz.2⟩
  exact ⟨hs,fun z hz => a.smooth z (hi hz),fun b c => (a.metric_cont b c).mono hi,
    fun z hz => a.ray z (hj hz),fun z hz => a.target z (hj hz),fun z hz => a.inward z (hj hz),
    fun z hz => a.distance z (hj hz),fun z hz => a.inverse z (hi hz)⟩

theorem covers :
    ∃ s, d.Radius L h s ∧
      ((extChartAt I (p:M)).symm ∘ d.map L) '' d.domain L s = closedBall (p:M) s := by
  let φ := extChartAt I (p:M)
  have hc := (continuousAt_extChartAt (I:=I) (p:M)).tendsto
  have hi : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using L.symm.continuous.tendsto 0
  have hv := hi.comp (d.inv_limit.comp hc)
  have hn : ∀ᶠ q in 𝓝 (p:M), q ∈ (φ.symm ∘ d.map L) '' d.domain L r := by
    filter_upwards [extChartAt_source_mem_nhds (I:=I) (p:M),hc.eventually d.inverse_eq,
      hv.eventually (eventually_mem_set.mpr (closedBall_mem_nhds (0:E) a.pos))] with q hq he hl
    let z := L.symm (d.e.symm (φ q))
    have heq : d.map L z = φ q := by
      change d.e (L (L.symm _)) = _
      rw [L.apply_symm_apply]
      exact he
    have hm : d.map L z ∈ range I := by rw [heq]; exact mem_range_self _
    exact ⟨z,⟨hl,hm⟩,(congrArg φ.symm heq).trans (φ.left_inv hq)⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let s := min r (δ/2)
  have hs := a.shrink (lt_min a.pos (half_pos hδ)) (min_le_left _ _)
  refine ⟨s,hs,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_comm,Function.comp_apply,hs.distance z hz]
    simpa only [mem_closedBall,dist_zero_right] using hz.1
  · intro q hq
    have ht : s < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    obtain ⟨z,hz,rfl⟩ := hu q (closedBall_subset_ball ht hq)
    rw [mem_closedBall,dist_comm,Function.comp_apply,a.distance z hz] at hq
    exact ⟨z,⟨by rwa [mem_closedBall,dist_zero_right],hz.2⟩,rfl⟩

end Radius
end NormalDisk
end BoundaryArea.LC
