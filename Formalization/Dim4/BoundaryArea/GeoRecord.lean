import BoundaryArea.Arc

/-! 用位置、速度这一对坐标记录测地线族的光滑依赖。 -/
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

def recordAt (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (p : M) (γ : ℝ → M) (t : ℝ) : E × E :=
  (extChartAt I p (γ t),deriv (extChartAt I p ∘ γ) t)

def Stage (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (S : E → ℝ → M) (z : E) (t : ℝ) (p : M) : Prop :=
  ∃ P : E → E × E, ContDiffAt ℝ 1 P z ∧ ∀ᶠ w in 𝓝 z,
    ∃ γ, Arc I S w γ t ∧ γ t ∈ (extChartAt I p).source ∧ recordAt I p γ t = P w

theorem RegularGeo.record (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I p).source) :
    ContinuousAt (recordAt I p γ) t :=
  (h.2.2 p hp).self_of_nhds.phase.continuousAt

theorem RegularGeo.change [FiniteDimensional ℝ E] (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I p).source)
    (hq : γ t ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    recordAt I q γ t = (T (recordAt I p γ t).1,
      fderiv ℝ T (recordAt I p γ t).1 (recordAt I p γ t).2) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have ht : ContDiffAt ℝ 3 T (extChartAt I p (γ t)) :=
    (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp (interior_chart hp h.2.1))
  have he : extChartAt I q ∘ γ =ᶠ[𝓝 t] T ∘ (extChartAt I p ∘ γ) := by
    filter_upwards [h.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with s hs
    simp only [T,Function.comp_apply,(extChartAt I p).left_inv hs]
  have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (h.2.2 p hp).self_of_nhds.1
  exact Prod.ext he.eq_of_nhds (he.deriv_eq.trans hd.deriv)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Arc.same_record (h : Arc I S z γ t) (k : Arc I S z η t) (p : M) :
    recordAt I p γ t = recordAt I p η t := by
  have he : γ =ᶠ[𝓝[≤] t] η := by
    filter_upwards [Icc_mem_nhdsLE h.pos] with s hs
    exact h.match_on k.cont k.start (fun u hu => k.smooth u (Ioo_subset_Ioc_self hu)) hs
  have hd := (h.smooth _ ⟨h.pos,le_rfl⟩).unique (k.smooth _ ⟨k.pos,le_rfl⟩) he
  exact Prod.ext (congrArg (extChartAt I p) hd.eq_of_nhds) (hd.fun_comp (extChartAt I p)).deriv_eq

end BoundaryArea.LC
