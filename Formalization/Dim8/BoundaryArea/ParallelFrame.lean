import BoundaryArea.CovariantPath
import BoundaryArea.Components

/-! 在给定的内点测地线上构造局部平行场，证明平行移动保持内积。 -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC

theorem const_germ {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = f 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  apply (convex_ball 0 r).is_const_of_fderivWithin_eq_zero
    (fun x hx => (hb x hx).differentiableAt.differentiableWithinAt) _ ht (mem_ball_self hr)
  intro x hx
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)]
  ext
  simp [← deriv_fderiv,(hb x hx).deriv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {c v X Y : ℝ → E}

def transport (g : E → Form E) (z : (E × E) × E) :=
  (spray g z.1, -gamma g z.1.1 z.1.2 z.2)

def Parallel (g : E → Form E) (c X : ℝ → E) :=
  ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ X t ∧ covD g c X t = 0

theorem parallel_local (h : MetricAt g (c 0))
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g c v t) (w : E) :
    ∃ X : ℝ → E, X 0 = w ∧ Parallel g c X := by
  haveI := FiniteDimensional.complete ℝ E
  let z := ((c 0,v 0),w)
  have ht : ContDiffAt ℝ 1 (transport g) z := by
    have hp : ContDiffAt ℝ 1 (Prod.fst : (E × E) × E → E × E) z := contDiffAt_fst
    have hg := h.regular.comp z hp.fst
    exact ((h.sprayC (v 0)).comp z hp).prodMk
      ((hg.clm_apply hp.snd).clm_apply contDiffAt_snd).neg
  obtain ⟨q,hq,ε,hε,hd⟩ := ht.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h₀ : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := by simp [hε]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt q (transport g (q t)) t :=
    (eventually_mem_set.mpr (Ioo_mem_nhds h₀.1 h₀.2)).mono hd
  let r := fun t => (q t).1
  let X := fun t => (q t).2
  have hp : r =ᶠ[𝓝 0] (fun t => (c t,v t)) := by
    refine h.local_unique (v 0) r _ (congrArg Prod.fst hq) rfl ?_ ?_
    · exact he.mono fun t ht =>
        (ContinuousLinearMap.fst ℝ (E × E) E).hasFDerivAt.comp_hasDerivAt t ht
    · exact ha.mono fun _ h => h.1.prodMk h.2
  refine ⟨X,congrArg Prod.snd hq,?_⟩
  unfold Parallel
  filter_upwards [hp,he,ha] with t hq' hd' hc
  have hx : HasDerivAt X (-gamma g (r t).1 (r t).2 (X t)) t :=
    (ContinuousLinearMap.snd ℝ (E × E) E).hasFDerivAt.comp_hasDerivAt t hd'
  rw [hq'] at hx
  exact ⟨hx.differentiableAt,by rw [covD_value hc.1 hx]; exact neg_add_cancel _⟩

theorem parallel_metric (h : MetricAt g (c 0))
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g c v t)
    (hx : Parallel g c X) (hy : Parallel g c Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (c t) (X t) (Y t) = g (c 0) (X 0) (Y 0) := by
  apply const_germ (f:=fun t => g (c t) (X t) (Y t))
  unfold Parallel at hx hy
  filter_upwards [ha,hx,hy,ha.self_of_nhds.1.continuousAt.eventually h.eventually]
    with t ht h₁ h₂ hg
  have e := metric_along hg ht.1.differentiableAt h₁.1 h₂.1
  simpa only [h₁.2,h₂.2,map_zero,ContinuousLinearMap.zero_apply,add_zero] using e

theorem parallel_frame {m : ℕ} (h : MetricAt g (c 0))
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g c v t) {e : Fin m → E} (ho : Ortho (g (c 0)) e) :
    ∃ F : Fin m → ℝ → E, (∀ i, F i 0 = e i) ∧ (∀ i, Parallel g c (F i)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Ortho (g (c t)) (fun i => F i t) := by
  choose F hF hp using fun i => parallel_local h ha (e i)
  refine ⟨F,hF,hp,?_⟩
  unfold Ortho
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [parallel_metric h ha (hp i) (hp j)] with t ht
  rw [ht,hF,hF]
  exact ho i j

end BoundaryArea.LC
