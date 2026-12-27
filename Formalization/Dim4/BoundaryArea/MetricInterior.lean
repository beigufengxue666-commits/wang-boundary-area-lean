import BoundaryArea.RelativeMetric
import BoundaryArea.GeoSpray

/-! 图中心为内点时，从切丛的黎曼度量得到局部测地线方程的解。 -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem gammaOn_eq (hn : S ∈ 𝓝 x) :
    gammaOn g S x = gamma g x := by
  exact congrArg (symbols (g x)) (fderivWithin_of_mem_nhds (𝕜:=ℝ) (f:=g) hn)

theorem curvatureOn_eq (hn : S ∈ 𝓝 x) :
    curvatureOn g S x = curvatureForm (gamma g x) (fderiv ℝ (gamma g) x) := by
  have he : gammaOn g S =ᶠ[𝓝 x] gamma g := by
    filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr hn)] with y hy
    exact gammaOn_eq (eventually_mem_set.mp hy)
  rw [curvatureOn,gammaOn_eq hn]
  exact congrArg (curvatureForm (gamma g x))
    ((fderivWithin_of_mem_nhds (𝕜:=ℝ) (f:=gammaOn g S) hn).trans he.fderiv_eq)

theorem metricAt_interior (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hn : S ∈ 𝓝 x) : MetricAt g x := by
  rw [nhdsWithin_eq_nhds.mpr hn] at hp
  exact ⟨h.contDiffAt hn,hp⟩

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem interiorMetric {p : M} (hp : p ∈ I.interior M) :
    MetricAt (metricIn I p) (extChartAt I p p) :=
  metricAt_interior (metricIn_smooth I p) (positive_in I p) (mem_interior_iff_mem_nhds.mp hp)

variable [FiniteDimensional ℝ E]

theorem local_geodesic {p : M} (hp : p ∈ I.interior M) (w : TangentSpace I p) :
    ∃ c v : ℝ → E, c 0 = extChartAt I p p ∧ v 0 = coframe I p w ∧
      ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε,
        GeodesicAt (metricIn I p) c v t ∧ MetricAt (metricIn I p) (c t) ∧
        c t ∈ (extChartAt I p).target := by
  obtain ⟨c,v,hc,hv,ε,hε,hs⟩ := (interiorMetric I hp).geodesic (coframe I p w)
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε,hε⟩
  have ht : Tendsto c (𝓝 0) (𝓝 (extChartAt I p p)) := by
    rw [← hc]; exact (hs 0 h₀).1.1.continuousAt.tendsto
  have hm : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
    rw [← nhdsWithin_eq_nhds.mpr hn]
    exact extChartAt_target_mem_nhdsWithin p
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (Ioo_mem_nhds h₀.1 h₀.2)).and (ht.eventually (eventually_mem_set.mpr hm)))
  refine ⟨c,v,hc,hv,δ,hδ,?_⟩
  intro t h
  obtain ⟨ha,hb⟩ := hd t (by simpa [Real.ball_eq_Ioo] using h)
  exact ⟨(hs t ha).1,(hs t ha).2,hb⟩

end BoundaryArea.LC
