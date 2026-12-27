import BoundaryArea.GeoSplice

/-! 在统一时间窗中重新启动初值问题，输出对初始参数和时间联合可微的解。 -/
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


def SolvesWindow (g : E → Form E) (U : Set E) (Y : E × ℝ → E × E)
    (w : E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContDiffAt ℝ 1 Y (w,t) ∧ (Y (w,t)).1 ∈ U ∧
    ∀ᶠ s in 𝓝 t, MetricAt g (Y (w,s)).1 ∧
      GeodesicAt g (fun r => (Y (w,r)).1) (fun r => (Y (w,r)).2) s

theorem restart_window {g : E → Form E} {X : E × E} {U : Set E}
    (hg : MetricAt g X.1) (hu : U ∈ 𝓝 X.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ≤ b → b-a < δ →
      ∀ P : E → E × E, ContDiffAt ℝ 1 P z → dist (P z) X < δ →
      ∃ Y : E × ℝ → E × E, ∀ᶠ w in 𝓝 z, Y (w,a) = P w ∧ SolvesWindow g U Y w a b := by
  obtain ⟨Φ,hΦ⟩ := hg.flow_one X.2
  have h₀ : Φ (X,0) = X := hΦ.self_of_nhds.2.1
  have hc : Tendsto (fun y => (Φ y).1) (𝓝 (X,0)) (𝓝 X.1) := by
    simpa only [h₀] using (show ContinuousAt Φ (X,0) from hΦ.self_of_nhds.1.continuousAt).fst.tendsto
  have h : ∀ᶠ y in 𝓝 (X,(0:ℝ)), (ContDiffAt ℝ 1 Φ y ∧ Runs g Φ y) ∧
      (Φ y).1 ∈ U ∧ MetricAt g (Φ y).1 :=
    hΦ.and ((hc.eventually (eventually_mem_set.mpr hu)).and (hc.eventually hg.eventually))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ,hδ,?_⟩
  intro a b hab hδ' P hP hd
  let T := fun y : E × ℝ => (P y.1,y.2-a)
  refine ⟨Φ ∘ T,?_⟩
  filter_upwards [hP.eventually (by simp),hP.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show P z ∈ ball X δ from hd))] with w hw hw'
  have ht (s : ℝ) (hs : |s-a| < δ) : T (w,s) ∈ ball (X,(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hw',by simpa only [T,Real.dist_eq,sub_zero] using hs⟩
  refine ⟨?_,?_⟩
  · have hk := (hb _ (ht a (by simpa using hδ))).1.2.1
    simpa only [Function.comp_apply,T,sub_self] using hk
  intro t ht'
  have hta : |t-a| < δ := by rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]; linarith [ht'.2]
  have hk := hb _ (ht t hta)
  have hT : ContDiffAt ℝ 1 T (w,t) :=
    (hw.comp _ contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  refine ⟨hk.1.1.comp _ hT,hk.2.1,?_⟩
  filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually
    (gt_mem_nhds hta)] with s hs
  have hl := hb _ (ht s hs)
  exact ⟨hl.2.2,GeodesicAt.move (s:=s) (u:=a)
    (c:=fun u => (Φ (P w,u)).1) (v:=fun u => (Φ (P w,u)).2) hl.1.2.2⟩

end BoundaryArea.LC
