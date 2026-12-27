import BoundaryArea.GeoLift

/-! 连接任意坐标初值解与已有的内点弧。 -/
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

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem RegularGeo.extended (h : RegularGeo I γ t)
    (hp : γ t ∈ (extChartAt I q).source) (he : EqOn g (metricIn I q) (range I))
    (hg : MetricAt g (extChartAt I q (γ t))) :
    ∀ᶠ s in 𝓝 t, GeodesicAt g (extChartAt I q ∘ γ) (deriv (extChartAt I q ∘ γ)) s := by
  haveI := FiniteDimensional.complete ℝ E
  have hh := h.2.2 q hp
  have hu := hh.self_of_nhds.1.continuousAt
  filter_upwards [hh,hu.eventually hg.eventually,hu.preimage_mem_nhds
    (isOpen_interior.mem_nhds (interior_chart hp h.2.1))] with s hs hm hi
  have hk := gamma_extension he I.uniqueDiffOn (interior_subset hi) hm
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hi)] at hk
  refine ⟨hs.1,?_⟩
  rw [← hk]
  exact hs.2

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem RegularGeo.match_chart (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I q).source)
    (he : EqOn g (metricIn I q) (range I)) (hi : recordAt I q γ t = (x t,v t))
    (hh : ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s) :
    extChartAt I q ∘ γ =ᶠ[𝓝 t] x := by
  have hx : extChartAt I q (γ t) = x t := congrArg Prod.fst hi
  have hg : MetricAt g (extChartAt I q (γ t)) := hx.symm ▸ hh.self_of_nhds.1
  exact chart_ivp (c:=extChartAt I q ∘ γ) (t:=t) hg (h.extended hp he hg)
    (hh.mono fun _ hs => hs.2) hx (congrArg Prod.snd hi)

theorem Arc.splice (h : Arc I S z γ a) (hp : γ a ∈ (extChartAt I q).source)
    (he : EqOn g (metricIn I q) (range I)) (hi : recordAt I q γ a = (x a,v a))
    (hab : a ≤ b)
    (hh : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s)
    (ht : ∀ t ∈ Icc a b, x t ∈ interior (extChartAt I q).target) :
    ∃ η, Arc I S z η b ∧ η b ∈ (extChartAt I q).source ∧ recordAt I q η b = (x b,v b) := by
  let φ := extChartAt I q
  have ha := h.smooth _ ⟨h.pos,le_rfl⟩
  have hx := ha.match_chart hp he hi (hh a (left_mem_Icc.mpr hab))
  have hk : γ =ᶠ[𝓝 a] φ.symm ∘ x := by
    filter_upwards [hx,ha.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with s hs hu
    exact (φ.left_inv hu).symm.trans (congrArg φ.symm hs)
  obtain ⟨η,k,hn⟩ := h.extend hab hk (fun s hs => (lift_solution he (hh s hs) (ht s hs)).1)
  have hb := right_mem_Icc.mpr hab
  have hu := hn b hb
  have hd := (lift_solution he (hh b hb) (ht b hb)).2
  refine ⟨η,k,by rw [hu.eq_of_nhds]; exact hd.1,Eq.trans ?_ hd.2⟩
  exact Prod.ext (congrArg φ hu.eq_of_nhds) (hu.fun_comp φ).deriv_eq

end BoundaryArea.LC
