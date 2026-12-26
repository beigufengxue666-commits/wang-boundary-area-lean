import BoundaryArea.ChartChange
import BoundaryArea.Inward

/-! 给出 M 中的曲线，要求在每一张含当前点的首选图中满足测地线方程。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q : M} {c v : ℝ → E} {t : ℝ}

def InCharts (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (f : ℝ → M) (V : ∀ t, TangentSpace I (f t)) (t : ℝ) : Prop :=
  ∀ q : M, f t ∈ (extChartAt I q).source →
    GeodesicAt (metricIn I q) (extChartAt I q ∘ f)
      (fun s => (trivAt I q).continuousLinearMapAt ℝ (f s) (V s)) t

theorem geodesic_in_charts (hy : c t ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm (c t) ∈ I.interior M) (hg : GeodesicAt (metricIn I p) c v t) :
    InCharts I ((extChartAt I p).symm ∘ c)
      (fun s => liftAt I p ((extChartAt I p).symm (c s)) (v s)) t := by
  haveI := FiniteDimensional.complete ℝ E
  intro q hq
  let x := (extChartAt I p).symm (c t)
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq' : x ∈ (extChartAt I q).source := hq
  have hx : extChartAt I p x = c t := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  have hpull := chart_pulls hp hq' hn
  have ht := (change_smooth hp hq').contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  have ha := metric_on_chart hp hn
  have hb := metric_on_chart hq' (interior_chart hq' hi)
  rw [hx] at hpull ht ha hn
  have hk : MetricAt (metricIn I q) (T (c t)) := hb
  have he := hpull.geodesic ha hk (ht.of_le (by norm_num)) hg
  let f := (extChartAt I p).symm ∘ c
  let W := fun s => (trivAt I q).continuousLinearMapAt ℝ (f s) (liftAt I p (f s) (v s))
  have hct : Tendsto c (𝓝 t) (𝓝[range I] (c t)) := by
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hn)]
    exact hg.1.continuousAt
  have hft : Tendsto f (𝓝 t) (𝓝 x) := by
    have hl : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range' hp).le
    rw [hx] at hl
    exact hl.comp hct
  have hW : W =ᶠ[𝓝 t] fun s => fderiv ℝ T (c s) (v s) := by
    filter_upwards [hct (extChartAt_target_mem_nhdsWithin_of_mem hy),
      hg.1.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hn),
      hft (extChartAt_source_mem_nhds' hq')] with s hs hsi hsq
    have h₁ : f s ∈ (extChartAt I p).source := (extChartAt I p).map_target hs
    have h₂ : f s ∈ (extChartAt I q).source := hsq
    have h₃ : f s ∈ (trivAt I q).baseSet := by
      change f s ∈ (chartAt H q).source
      rwa [← extChartAt_source I]
    have h₄ : extChartAt I p (f s) = c s := (extChartAt I p).right_inv hs
    have h₅ := hasFDerivWithinAt_tangentCoordChange ⟨h₁,h₂⟩
    rw [h₄] at h₅
    have h₆ := (h₅.hasFDerivAt (mem_interior_iff_mem_nhds.mp hsi)).fderiv
    unfold W T
    rw [h₆,← lift_change h₁ h₂]
    exact (trivAt I q).continuousLinearMapAt_symmL (R:=ℝ) h₃ _
  have h₀ := hW.eq_of_nhds
  change GeodesicAt (metricIn I q) (T ∘ c) W t
  refine ⟨?_,?_⟩
  · rw [h₀]; exact he.1
  · rw [h₀]
    exact he.2.congr_of_eventuallyEq hW

end BoundaryArea.LC
