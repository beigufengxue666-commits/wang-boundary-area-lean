import BoundaryArea.ChartIVP
import BoundaryArea.PropagateEq
import BoundaryArea.Shooting

/-! 在内点邻域中的测地线可局部比较。速度始终取坐标曲线本身的导数。 -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

def RegularGeo (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] (γ : ℝ → M) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ γ t ∈ I.interior M ∧
    ∀ q : M, γ t ∈ (extChartAt I q).source →
      ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (extChartAt I q ∘ γ)
        (deriv (extChartAt I q ∘ γ)) s

theorem RegularGeo.congr (h : RegularGeo I γ t) (he : η =ᶠ[𝓝 t] γ) : RegularGeo I η t := by
  refine ⟨h.1.congr he.symm,by rw [he.eq_of_nhds]; exact h.2.1,?_⟩
  intro q hq
  rw [he.eq_of_nhds] at hq
  have ha := he.fun_comp (extChartAt I q)
  have hb : deriv (extChartAt I q ∘ η) =ᶠ[𝓝 t] deriv (extChartAt I q ∘ γ) :=
    ha.deriv
  filter_upwards [h.2.2 q hq,eventually_eventually_nhds.mpr ha,
    eventually_eventually_nhds.mpr hb] with s hs ha' hb'
  exact hs.transfer ha' hb'

theorem regular_local {V : ∀ s, TangentSpace I (γ s)}
    (h : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ I.interior M ∧ InCharts I γ V s) :
    RegularGeo I γ t := by
  refine ⟨h.self_of_nhds.1,h.self_of_nhds.2.1,?_⟩
  intro q hq
  let W := fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (V s)
  have hh : ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (extChartAt I q ∘ γ) W s := by
    filter_upwards [h,h.self_of_nhds.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)]
      with s hs hu
    exact hs.2.2 q hu
  have he : deriv (extChartAt I q ∘ γ) =ᶠ[𝓝 t] W := hh.mono fun _ hs => hs.1.deriv
  filter_upwards [hh,eventually_eventually_nhds.mpr he] with s hs hd
  exact hs.transfer EventuallyEq.rfl hd


end BoundaryArea.LC
