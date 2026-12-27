import BoundaryArea.ChartMetric
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! 对二阶连续可微的正定度量构造局部测地线，含初值的局部唯一性。
这里求的是开图上的解，未断言它在给定边界内停留的时间。 -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E}

def spray (g : E → Form E) (q : E × E) : E × E :=
  (q.2, - gamma g q.1 q.2 q.2)

theorem MetricAt.sprayC (h : MetricAt g x) (v : E) :
    ContDiffAt ℝ 1 (spray g) (x,v) := by
  have ha := h.regular.comp (x,v) contDiffAt_fst
  exact contDiffAt_snd.prodMk ((ha.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

theorem MetricAt.flow (h : MetricAt g x) (v : E) :
    ∃ Φ : E × E → ℝ → E × E, ∀ᶠ z in 𝓝 (x,v) ×ˢ 𝓝 (0:ℝ),
      Φ z.1 0 = z.1 ∧ HasDerivAt (Φ z.1) (spray g (Φ z.1 z.2)) z.2 := by
  haveI := FiniteDimensional.complete ℝ E
  exact (h.sprayC v).exists_eventually_eq_hasDerivAt 0

def GeodesicAt (g : E → Form E) (c v : ℝ → E) (t : ℝ) : Prop :=
  HasDerivAt c (v t) t ∧ HasDerivAt v (-gamma g (c t) (v t) (v t)) t

theorem MetricAt.geodesic (h : MetricAt g x) (w : E) :
    ∃ c v : ℝ → E, c 0 = x ∧ v 0 = w ∧
      ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, GeodesicAt g c v t ∧ MetricAt g (c t) := by
  obtain ⟨Φ,hΦ⟩ := h.flow w
  rw [← nhds_prod_eq] at hΦ
  have ht : Tendsto (fun t : ℝ => ((x,w),t)) (𝓝 0) (𝓝 ((x,w),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have H := ht.eventually hΦ
  have h₀ : Φ (x,w) 0 = (x,w) := H.self_of_nhds.1
  let c := fun t => (Φ (x,w) t).1
  let v := fun t => (Φ (x,w) t).2
  have hc : Tendsto c (𝓝 0) (𝓝 x) := by
    have hk : ContinuousAt (Φ (x,w)) 0 := H.self_of_nhds.2.continuousAt
    simpa [h₀] using hk.fst.tendsto
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff_ball.mp (H.and (hc.eventually h.eventually))
  refine ⟨c,v,congrArg Prod.fst h₀,congrArg Prod.snd h₀,ε,hε,?_⟩
  intro t ht
  have hq := hs t (show t ∈ Metric.ball (0:ℝ) ε by simpa [Real.ball_eq_Ioo] using ht)
  have hd : HasDerivAt (Φ (x,w)) (spray g (Φ (x,w) t)) t := hq.1.2
  exact ⟨⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd⟩,hq.2⟩

theorem MetricAt.local_unique (h : MetricAt g x) (v : E) (p q : ℝ → E × E)
    (hp : p 0 = (x,v)) (hq : q 0 = (x,v))
    (a : ∀ᶠ t in 𝓝 0, HasDerivAt p (spray g (p t)) t)
    (b : ∀ᶠ t in 𝓝 0, HasDerivAt q (spray g (q t)) t) : p =ᶠ[𝓝 0] q := by
  obtain ⟨K,U,hU,hl⟩ := (h.sprayC v).exists_lipschitzOnWith
  have ht : Tendsto p (𝓝 0) (𝓝 (x,v)) := by
    rw [← hp]; exact a.self_of_nhds.continuousAt.tendsto
  have ht' : Tendsto q (𝓝 0) (𝓝 (x,v)) := by
    rw [← hq]; exact b.self_of_nhds.continuousAt.tendsto
  exact ODE_solution_unique_of_eventually (v:=fun _ => spray g) (s:=fun _ => U)
    (Eventually.of_forall fun _ => hl) (a.and (ht.eventually (eventually_mem_set.mpr hU)))
    (b.and (ht'.eventually (eventually_mem_set.mpr hU))) (hp.trans hq.symm)

end BoundaryArea.LC
