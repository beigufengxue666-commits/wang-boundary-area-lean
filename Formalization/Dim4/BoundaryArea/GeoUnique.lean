import BoundaryArea.RegularGeo
noncomputable section
set_option maxHeartbeats 1900000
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
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem RegularGeo.unique (h : RegularGeo I γ t) (k : RegularGeo I η t)
    (he : γ =ᶠ[𝓝[≤] t] η) : γ =ᶠ[𝓝 t] η := by
  let p := γ t
  let φ := extChartAt I p
  have hx : γ t = η t := he.eq_of_nhdsWithin (by simp)
  have ha : γ t ∈ φ.source := mem_extChartAt_source _
  have hb : η t ∈ φ.source := by rw [← hx]; exact ha
  have hg := h.2.2 p ha
  have hk := k.2.2 p hb
  have h₁ := left_speed (he.fun_comp φ) hg.self_of_nhds.1 hk.self_of_nhds.1
  have h₂ := chart_ivp (t:=t) (c:=φ ∘ γ) (a:=φ ∘ η) (interiorMetric I h.2.1) hg hk (congrArg φ hx) h₁
  filter_upwards [h₂,h.1.preimage_mem_nhds (extChartAt_source_mem_nhds' ha),
    k.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hb)] with s hs hp hq
  exact φ.injOn hp hq hs

end BoundaryArea.LC
