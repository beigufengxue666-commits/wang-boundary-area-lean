import BoundaryArea.Trajectories
import BoundaryArea.SegmentUnique

/-! 同一个初向量只能决定一条全局最短射线。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Manifold Bundle Set Filter Metric Topology
namespace BoundaryArea.Intrinsic.Flow
variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M} {f : Flow E p} {r : ℝ} {z : E} {γ η : ℝ → M}

theorem Continues.cont (h : f.Continues r z γ) : ContinuousOn γ (Icc 0 1) := by
  intro s hs
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have hu : Tendsto (fun t : ℝ => |t-s| * ‖z‖) (𝓝 s) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y:=s))).abs.mul
      (continuous_const (y:=‖z‖))).tendsto s)
  apply (hu.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.isom t ht s hs).symm

theorem Continues.unit (h : f.Continues r z γ) (hz : 0 < ‖z‖) :
    UnitSegment (fun t => γ (t/‖z‖)) ‖z‖ := by
  have ht (t) (hh : t ∈ Icc 0 ‖z‖) : t/‖z‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hh.1 hz.le,(div_le_one hz).mpr hh.2⟩
  intro s hs t hh
  rw [h.isom _ (ht s hs) _ (ht t hh),← sub_div,abs_div,abs_of_pos hz,div_mul_cancel₀ _ hz.ne']

def Single (f : Flow E p) (r : ℝ) : Prop :=
  ∀ ⦃z : E⦄ ⦃γ η : ℝ → M⦄, f.Continues r z γ → f.Continues r z η → EqOn γ η (Icc 0 1)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 V (fun x : M => TangentSpace I x)]

theorem single_of_short (f : Flow E p) (hr : 0 < r) (hs : ShortCharts (I.interior M)) :
    f.Single r := by
  intro z γ η h k
  rcases (norm_nonneg z).eq_or_lt with he|hz
  · intro s ha
    have hb : s * ‖z‖ < r := by rwa [← he,mul_zero]
    exact (h.germ _ ha hb).2.trans (k.germ _ ha hb).2.symm
  have hi : MapsTo (fun s => γ (s/‖z‖)) (Ioo 0 ‖z‖) (I.interior M) :=
    fun _ ha => hs.before hz h.cont h.isom ⟨div_pos ha.1 hz,(div_lt_one hz).mpr ha.2⟩
  have heq : (fun s => γ (s/‖z‖)) =ᶠ[𝓝[≥] (0:ℝ)] fun s => η (s/‖z‖) := by
    filter_upwards [Ico_mem_nhdsGE (lt_min hz hr)] with s ha
    have hb : s/‖z‖ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha.1 hz.le,(div_le_one hz).mpr (ha.2.le.trans (min_le_left _ _))⟩
    have ht : s / ‖z‖ * ‖z‖ < r := by
      rw [div_mul_cancel₀ _ hz.ne']
      exact ha.2.trans_le (min_le_right _ _)
    exact (h.germ _ hb ht).2.trans (k.germ _ hb ht).2.symm
  have H' := LC.segment_unique (h.unit hz) (k.unit hz) hi heq
  intro t ht
  have hh := H' (show t * ‖z‖ ∈ Icc 0 ‖z‖ from
    ⟨mul_nonneg ht.1 hz.le,mul_le_of_le_one_left hz.le ht.2⟩)
  simpa only [mul_div_cancel_right₀ _ hz.ne'] using hh

end BoundaryArea.Intrinsic.Flow
