import BoundaryArea.DiskMin

/-! 统一选择速度球，使端点在半空间内的全部射线最短。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem rays_near {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∀ᶠ v in 𝓝 (0:E), d.e v ∈ range I →
      GoodRay g d.e v ∧ MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target ∧
      (v ≠ 0 → 0 < h v) ∧
      dist p ((extChartAt I p).symm (d.e v)) = Real.sqrt (g (extChartAt I p p) v v) := by
  let φ := extChartAt I p
  have ht : ∀ᶠ y in 𝓝 (φ p), y ∈ range I → y ∈ φ.target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hl : Tendsto d.e (𝓝 0) (𝓝 (φ p)) := by
    simpa only [d.germ.origin] using d.smooth.continuousAt.tendsto
  have hu : Tendsto φ.symm (𝓝[range I] (φ p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range' (I:=I) (mem_extChartAt_source p)).le
  have hg : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [hg,d.in_neighborhood ht,d.stay hb hx,d.e.open_source.mem_nhds d.source,
    hl.eventually (eventually_nhdsWithin_iff.mp (hu.eventually (d.distance_eq he)))]
    with v hv ha hs hi hd
  intro hy
  have h₀ : 0 ≤ h (d.e v) := by rwa [hr] at hy
  have hm : MapsTo (radial d.e v) (Icc 0 1) φ.target := by
    intro t h₁
    apply ha t h₁
    rw [hr]
    by_cases hn : v = 0
    · change 0 ≤ h (d.e (t • v))
      rw [hn,smul_zero,d.germ.origin,hx]
    · exact (hs hn h₀).1 t h₁
  have hz : d.e v ∈ φ.target := by
    simpa only [radial,one_smul] using hm (right_mem_Icc.mpr zero_le_one)
  have hi' : d.e.symm (φ (φ.symm (d.e v))) = v := by rw [φ.right_inv hz,d.e.left_inv hi]
  exact ⟨hv,hm,fun hn => (hs hn h₀).2,(hd hy v hi' hv hm).1⟩

end NormalDisk
end BoundaryArea.LC
