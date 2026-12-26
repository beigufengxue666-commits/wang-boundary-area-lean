import BoundaryArea.ManifoldVelocity
import BoundaryArea.ChartTravel

/-! 用曲线自身的流形微分作为速度，消除外给的速度场。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q : M} {c v : ℝ → E} {t : ℝ}


omit [FiniteDimensional ℝ E] in
theorem GeodesicAt.transfer {g : E → Form E} {a b : ℝ → E}
    (h : GeodesicAt g c v t) (ha : a =ᶠ[𝓝 t] c) (hb : b =ᶠ[𝓝 t] v) :
    GeodesicAt g a b t := by
  unfold GeodesicAt
  rw [ha.eq_of_nhds,hb.eq_of_nhds]
  exact ⟨h.1.congr_of_eventuallyEq ha,h.2.congr_of_eventuallyEq hb⟩

theorem actual_velocity {γ : ℝ → M}
    (h : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ (extChartAt I p).source ∧
      γ s ∈ I.interior M ∧ extChartAt I p (γ s) = c s ∧ GeodesicAt (metricIn I p) c v s)
    (hu : metricIn I p (c t) (v t) (v t) = 1) :
    InCharts I γ (fun s => mfderiv 𝓘(ℝ) I γ s 1) t ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ ‖mfderiv 𝓘(ℝ) I γ t 1‖^2 = 1 := by
  let φ := extChartAt I p
  let W := fun s => liftAt I p (γ s) (v s)
  have he : γ =ᶠ[𝓝 t] φ.symm ∘ c := by
    filter_upwards [h] with s hs
    exact (φ.left_inv hs.2.1).symm.trans (congrArg φ.symm hs.2.2.2.1)
  have hw : ∀ᶠ s in 𝓝 t, InCharts I γ W s := by
    filter_upwards [h,eventually_eventually_nhds.mpr he] with s hs he'
    change γ =ᶠ[𝓝 s] φ.symm ∘ c at he'
    have hy : c s ∈ φ.target := by rw [← hs.2.2.2.1]; exact φ.map_source hs.2.1
    have hi : φ.symm (c s) ∈ I.interior M := by
      have hh : γ s = φ.symm (c s) := he'.eq_of_nhds
      rw [← hh]; exact hs.2.2.1
    intro q hq
    have hg := geodesic_in_charts hy hi hs.2.2.2.2 q (he'.eq_of_nhds ▸ hq)
    let T := fun (b : ℝ) (x : M) => (trivAt I q).continuousLinearMapAt ℝ x
      (liftAt I p x (v b))
    have ha : (extChartAt I q ∘ γ) =ᶠ[𝓝 s] extChartAt I q ∘ (φ.symm ∘ c) :=
      he'.fun_comp (extChartAt I q)
    have hb : (fun b => T b (γ b)) =ᶠ[𝓝 s] fun b => T b (φ.symm (c b)) :=
      he'.mono fun b hb' => congrArg (T b) hb'
    change GeodesicAt (metricIn I q) (extChartAt I q ∘ γ) (fun b => T b (γ b)) s
    exact hg.transfer ha hb
  have hv : ∀ᶠ s in 𝓝 t, mfderiv 𝓘(ℝ) I γ s 1 = W s := by
    filter_upwards [h,hw] with s hs hs'
    exact (hs'.velocity hs.1).2
  obtain ⟨hc,hp,_,heq,hg⟩ := h.self_of_nhds
  have hd := (hw.self_of_nhds.velocity hc).1
  refine ⟨?_,hd,?_⟩
  · intro q hq
    have hb : (fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (mfderiv 𝓘(ℝ) I γ s 1))
        =ᶠ[𝓝 t] fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (W s) :=
      hv.mono fun s hs => congrArg _ hs
    have hh := hw.self_of_nhds q hq
    exact hh.transfer EventuallyEq.rfl hb
  · have ha : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] c := h.mono fun _ hs => hs.2.2.2.1
    have hh := chart_velocity hd hp
    dsimp only at hh
    rw [← hh,(hg.1.congr_of_eventuallyEq ha).deriv,Function.comp_apply,heq,hu]

end BoundaryArea.LC
