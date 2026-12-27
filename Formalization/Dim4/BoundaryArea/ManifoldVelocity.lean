import BoundaryArea.ChartPush
import BoundaryArea.ManifoldGeodesic
import BoundaryArea.CovariantPath

/-! 测地线在真实切空间中的速度及速度平方的导数。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : ℝ → M} {V : ∀ t, TangentSpace I (f t)} {t : ℝ}

theorem InCharts.velocity (h : InCharts I f V t) (hc : ContinuousAt f t) :
    MDifferentiableAt 𝓘(ℝ,ℝ) I f t ∧
      mfderiv 𝓘(ℝ,ℝ) I f t (show TangentSpace 𝓘(ℝ,ℝ) t from (1:ℝ)) = V t := by
  have hd := (h (f t) (mem_extChartAt_source _)).1
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) I f t :=
    (mdifferentiableAt_iff _ _).mpr ⟨hc,hd.differentiableAt.differentiableWithinAt⟩
  refine ⟨hm,?_⟩
  rw [mfderiv,if_pos hm]
  change fderivWithin ℝ (extChartAt I (f t) ∘ f) (range (𝓘(ℝ,ℝ))) t (1:ℝ) = (show E from V t)
  have he := center_vector (V t)
  rw [coframe,Trivialization.coe_continuousLinearEquivAt_eq] at he
  rw [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  exact hd.deriv.trans he

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)]

theorem InCharts.speed (h : InCharts I f V t) (hc : ContinuousAt f t)
    (hi : f t ∈ I.interior M) :
    HasDerivAt (fun s => inner ℝ (V s) (V s)) 0 t := by
  have hp : f t ∈ (extChartAt I (f t)).source := mem_extChartAt_source _
  have hd := (h (f t) hp).speed_deriv (metric_on_chart hp hi)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I) (f t))] with s hs
  have hu : f s ∈ (trivAt I (f t)).baseSet := by
    change f s ∈ (chartAt H (f t)).source
    rwa [← extChartAt_source I]
  have he := (trivAt I (f t)).symmL_continuousLinearMapAt (R:=ℝ) hu (V s)
  simp only [Function.comp_apply,metricIn,(extChartAt I (f t)).left_inv hs,
    metricAtPoint_apply,liftAt,he]

end BoundaryArea.LC
