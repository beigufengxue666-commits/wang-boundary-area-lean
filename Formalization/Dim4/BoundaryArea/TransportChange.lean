import BoundaryArea.AlongTransport

/-! 在相对导数下证明沿曲线平行方程的坐标不变性，并从局部二阶延拓构造解。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ : ℝ → M} {t : ℝ} {S : Set ℝ} {X Y : ∀ u, TangentSpace I (γ u)}

variable {p q : M}

omit [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem in_triv {x : M} (hp : x ∈ (extChartAt I p).source) :
    x ∈ (trivAt I p).baseSet := by
  change x ∈ (chartAt H p).source
  rwa [← extChartAt_source I]

omit [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem chart_components (hp : γ t ∈ (extChartAt I p).source)
    (hq : γ t ∈ (extChartAt I q).source) (X : ∀ u, TangentSpace I (γ u)) :
    alongChart I γ q X t = tangentCoordChange I p q (γ t) (alongChart I γ p X t) := by
  have hv : liftAt I p (γ t) (alongChart I γ p X t) = X t :=
    (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hp) _
  rw [← lift_change hp hq] at hv
  change (trivAt I q).continuousLinearMapAt ℝ (γ t) (X t) = _
  rw [← hv]
  exact (trivAt I q).continuousLinearMapAt_symmL (R:=ℝ) (in_triv hq) _

omit [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem curve_change (hp : γ t ∈ (extChartAt I p).source)
    (hq : γ t ∈ (extChartAt I q).source) (hγ : ContinuousWithinAt γ S t)
    {v : E} (hv : HasDerivWithinAt (extChartAt I p ∘ γ) v S t) :
    HasDerivWithinAt (extChartAt I q ∘ γ) (tangentCoordChange I p q (γ t) v) S t := by
  have h₀ := hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩
  have h := h₀.comp_hasDerivWithinAt t hv (show MapsTo (extChartAt I p ∘ γ) S (range I) from fun _ _ => mem_range_self _)
  apply h.congr_of_eventuallyEq
  · filter_upwards [hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hp)] with s hs
    simp only [Function.comp_apply,(extChartAt I p).left_inv (show γ s ∈ (extChartAt I p).source from hs)]
  · simp only [Function.comp_apply,(extChartAt I p).left_inv hp]

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ : ℝ → M} {t : ℝ} {S : Set ℝ} {X Y : ∀ u, TangentSpace I (γ u)}

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)] {p q : M}

theorem parallel_in_charts (hp : γ t ∈ (extChartAt I p).source)
    (hγ : ContinuousWithinAt γ S t) (ht : UniqueDiffWithinAt ℝ S t)
    {v : E} (hv : HasDerivWithinAt (extChartAt I p ∘ γ) v S t)
    (hx : HasDerivWithinAt (alongChart I γ p X)
      (-(gammaOn (metricIn I p) (range I) (extChartAt I p (γ t)) v
        (alongChart I γ p X t))) S t) : ParallelAt I γ S X t := by
  intro q hq
  let φ := extChartAt I p
  let T := extChartAt I q ∘ φ.symm
  let D := fderivWithin ℝ T (range I)
  let z := φ (γ t)
  let L := tangentCoordChange I p q (γ t)
  have hz : z ∈ range I := mem_range_self _
  have hd : D z = L :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).fderivWithin (I.uniqueDiffOn _ hz)
  have hc : ContDiffWithinAt ℝ 2 D (range I) z :=
    (change_smooth hp hq).fderivWithin_right I.uniqueDiffOn (by norm_num) hz
  have hm : MapsTo (φ ∘ γ) S (range I) := fun _ _ => mem_range_self _
  have ha := ((hc.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hv hm).clm_apply hx
  have he : alongChart I γ q X =ᶠ[𝓝[S] t] fun s => D (φ (γ s)) (alongChart I γ p X s) := by
    filter_upwards [hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hp),
      hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq)] with s h₁ h₂
    have h₁' : γ s ∈ φ.source := h₁
    have h₂' : γ s ∈ (extChartAt I q).source := h₂
    have hd' : D (φ (γ s)) = tangentCoordChange I p q (γ s) :=
      (hasFDerivWithinAt_tangentCoordChange ⟨h₁',h₂'⟩).fderivWithin
        (I.uniqueDiffOn _ (mem_range_self _))
    rw [hd',chart_components h₁' h₂']
  have hch := connection_change_on hp hq v (alongChart I γ p X t)
  dsimp only at hch
  rw [(curve_change hp hq hγ hv).derivWithin ht,chart_components hp hq]
  have h₀ : (D ∘ φ ∘ γ) t = L := hd
  rw [h₀,map_neg,← sub_eq_add_neg] at ha
  rw [show fderivWithin ℝ D (range I) z v (alongChart I γ p X t) =
      L (gammaOn (metricIn I p) (range I) z v (alongChart I γ p X t)) -
      gammaOn (metricIn I q) (range I) (extChartAt I q (γ t)) (L v) (L (alongChart I γ p X t))
      from eq_sub_of_add_eq hch,sub_right_comm,sub_self,zero_sub] at ha
  exact ha.congr_of_eventuallyEq he (by rw [h₀]; exact chart_components hp hq X)
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ : ℝ → M} {t : ℝ} {S : Set ℝ} {X Y : ∀ u, TangentSpace I (γ u)}

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)] {p q : M}

def CurveModel (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    (γ : ℝ → M) (S : Set ℝ) (t : ℝ) : Prop :=
  ∃ (g : E → Form E) (c : ℝ → E), EqOn g (metricIn I (γ t)) (range I) ∧
    MetricAt g (c t) ∧ ContDiffAt ℝ 2 c t ∧ (extChartAt I (γ t) ∘ γ) =ᶠ[𝓝[S] t] c

theorem CurveModel.local_field (hm : CurveModel I γ S t) (hγ : ContinuousOn γ S)
    (hs : UniqueDiffOn ℝ S) (ht : t ∈ S) :
    ∃ U ∈ 𝓝 t, ∀ a ∈ U ∩ S, ∀ v : TangentSpace I (γ a),
      ∃ X : ∀ s, TangentSpace I (γ s), X a = v ∧ ∀ s ∈ U ∩ S, ParallelAt I γ S X s := by
  obtain ⟨g,c,he,hg,hc,hf⟩ := hm
  let p := γ t
  let φ := extChartAt I p
  let A := fun s => -(gamma g (c s) (deriv c s))
  have hh : ContDiffAt ℝ 1 (deriv c) t :=
    (hc.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))
  have ha : ContDiffAt ℝ 1 A t :=
    ((hg.regular.comp t (hc.of_le (by norm_num))).clm_apply hh).neg
  obtain ⟨U,hU,hsol⟩ := propagator_local ha
  have h' : ∀ᶠ s in 𝓝[S] t, s ∈ U ∧ γ s ∈ φ.source ∧ φ (γ s) = c s ∧
      DifferentiableAt ℝ c s ∧ MetricAt g (c s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,
      (hγ t ht).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I:=I) p),hf,
      mem_nhdsWithin_of_mem_nhds (hc.eventually (by norm_num)),
      mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually hg.eventually)] with s h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀,h₁,h₂,h₃.differentiableAt (by norm_num),h₄⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp h'
  let V := ball t r
  refine ⟨V,ball_mem_nhds t hr,fun a ha' v => ?_⟩
  obtain ⟨W,hW,hw⟩ := hsol a (hb ha').1 ((trivAt I p).continuousLinearMapAt ℝ (γ a) v)
  let X := fun s => liftAt I p (γ s) (W s)
  refine ⟨X,?_,?_⟩
  · unfold X
    rw [hW]
    exact (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) (in_triv (hb ha').2.1) _
  intro s hvs
  obtain ⟨hu,hp,hz,hd,hg'⟩ := hb hvs
  have hn : V ∩ S ∈ 𝓝[S] s := inter_mem (mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds hvs.1)) self_mem_nhdsWithin
  have h₁ : HasDerivWithinAt (φ ∘ γ) (deriv c s) S s := by
    apply hd.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ hz
    filter_upwards [hn] with y hy
    exact (hb hy).2.2.1
  apply parallel_in_charts hp (hγ s hvs.2) (hs s hvs.2) h₁
  have h₂ (y) (hy : y ∈ V ∩ S) : alongChart I γ p X y = W y :=
    (trivAt I p).continuousLinearMapAt_symmL (R:=ℝ) (in_triv (hb hy).2.1) _
  have h₃ : MetricAt g (extChartAt I p (γ s)) := by rw [show extChartAt I p (γ s) = _ from hz]; exact hg'
  rw [h₂ _ hvs,gamma_extension (x:=extChartAt I p (γ s)) (g:=metricIn I p) he I.uniqueDiffOn (mem_range_self _) h₃,
    show extChartAt I p (γ s) = _ from hz]
  apply (hw s hu).hasDerivWithinAt.congr_of_eventuallyEq _ (h₂ _ hvs)
  filter_upwards [hn] with y hy
  exact h₂ y hy
end BoundaryArea.LC
end
