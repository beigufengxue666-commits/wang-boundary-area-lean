import BoundaryArea.GeoStage

/-! 在图像内部把延拓度量的坐标解还原为流形测地线。 -/
noncomputable section
set_option maxHeartbeats 590000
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

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


variable {g : E → Form E} {x v : ℝ → E}

omit [RiemannianBundle (fun y : M => TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem chart_open_at (hp : p ∈ (extChartAt I q).source) (hi : p ∈ I.interior M) :
    extChartAt I q p ∈ interior (extChartAt I q).target := by
  haveI := FiniteDimensional.complete ℝ E
  apply mem_interior_iff_mem_nhds.mpr
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (interior_chart hp hi))]
  exact extChartAt_target_mem_nhdsWithin_of_mem ((extChartAt I q).map_source hp)

theorem lift_solution (he : EqOn g (metricIn I q) (range I))
    (hh : ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s)
    (ht : x t ∈ interior (extChartAt I q).target) :
    let η := (extChartAt I q).symm ∘ x
    RegularGeo I η t ∧ η t ∈ (extChartAt I q).source ∧ recordAt I q η t = (x t,v t) := by
  let φ := extChartAt I q
  let η := φ.symm ∘ x
  have hx := hh.self_of_nhds.2.1
  have hn := hx.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ht)
  have hd : φ ∘ η =ᶠ[𝓝 t] x := by
    filter_upwards [hn] with s hs
    exact φ.right_inv (interior_subset hs)
  refine ⟨regular_local (V:=fun s => liftAt I q (η s) (v s)) ?_,
    φ.map_target (interior_subset ht),Prod.ext hd.eq_of_nhds (hd.deriv_eq.trans hx.deriv)⟩
  filter_upwards [hn,hh] with s hs hg
  have h₁ : x s ∈ φ.target := interior_subset hs
  have h₂ : x s ∈ interior (range I) :=
    interior_mono (extChartAt_target_subset_range q) hs
  have hi : η s ∈ I.interior M := by
    apply chart_interior (φ.map_target h₁)
    rw [φ.right_inv h₁]
    exact h₂
  have hc : ContinuousAt φ.symm (x s) :=
    (continuousOn_extChartAt_symm q _ h₁).continuousAt (mem_interior_iff_mem_nhds.mp hs)
  refine ⟨hc.comp hg.2.1.continuousAt,hi,geodesic_in_charts h₁ hi ⟨hg.2.1,?_⟩⟩
  have hu := gamma_extension he I.uniqueDiffOn (interior_subset h₂) hg.1
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp h₂)] at hu
  rw [hu]
  exact hg.2.2

end BoundaryArea.LC
