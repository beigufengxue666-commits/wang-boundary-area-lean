import BoundaryArea.RegularDistance

/-! 沿曲线的相对平行方程、局部基本解、同值接缝和闭区间延拓。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {t : ℝ}

theorem propagator_local {A : ℝ → E →L[ℝ] E} (ha : ContDiffAt ℝ 1 A t) :
    ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ v : E, ∃ X : ℝ → E, X a = v ∧
      ∀ s ∈ U, HasDerivAt X (A s (X s)) s := by
  haveI := FiniteDimensional.complete ℝ E
  let F : ℝ × (E →L[ℝ] E) → ℝ × (E →L[ℝ] E) :=
    fun z => (1,(A z.1).comp z.2)
  let z := (t,ContinuousLinearMap.id ℝ E)
  have hf : ContDiffAt ℝ 1 F z :=
    contDiffAt_const.prodMk ((ha.comp z contDiffAt_fst).clm_comp contDiffAt_snd)
  obtain ⟨q,hq,r,hr,hd⟩ := hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  let P := fun s => (q s).2
  have h₀ : t ∈ Ioo (t-r) (t+r) := ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  have hc : ContinuousAt P t := (hd t h₀).continuousAt.snd
  have hp : (P t).det ≠ 0 := by
    unfold P
    rw [hq]
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) ≠ 0
    simp
  have hdet : ∀ᶠ s in 𝓝 t, (P s).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hc).eventually_ne hp
  have htime : ∀ s ∈ Ioo (t-r) (t+r), (q s).1 = s := by
    intro s hs
    let f := fun u => (q u).1 - u
    have h (u) (hu : u ∈ Ioo (t-r) (t+r)) : HasDerivAt f 0 u := by
      have hd' : HasDerivAt (fun x => (q x).1) 1 u :=
        (ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt u (hd u hu)
      simpa only [sub_self] using hd'.sub (hasDerivAt_id' u)
    have h' : f s = f t := by
      apply (convex_Ioo _ _).is_const_of_fderivWithin_eq_zero
        (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) _ hs h₀
      intro x hx
      rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
      ext
      simp [← deriv_fderiv,(h x hx).deriv]
    simpa [f,hq,z,sub_eq_zero] using h'
  refine ⟨_,inter_mem (isOpen_Ioo.mem_nhds h₀) hdet,fun a ha v => ?_⟩
  let B := (P a).toLinearMap.equivOfDetNeZero ha.2
  let w := B.symm v
  refine ⟨fun s => P s w,B.apply_symm_apply v,fun s hs => ?_⟩
  have h : HasDerivAt P ((A (q s).1).comp (P s)) s :=
    (ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt s (hd s hs.1)
  rw [htime s hs.1] at h
  simpa only [map_zero,add_zero,ContinuousLinearMap.comp_apply] using
    h.clm_apply (hasDerivAt_const s w)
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

def alongChart (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (γ : ℝ → M) (p : M) (X : ∀ u, TangentSpace I (γ u)) (t : ℝ) : E :=
  (trivAt I p).continuousLinearMapAt ℝ (γ t) (X t)

def ParallelAt (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    (γ : ℝ → M) (S : Set ℝ) (X : ∀ u, TangentSpace I (γ u)) (t : ℝ) : Prop :=
  ∀ p : M, γ t ∈ (extChartAt I p).source →
    HasDerivWithinAt (alongChart I γ p X)
      (-(gammaOn (metricIn I p) (range I) (extChartAt I p (γ t))
        (derivWithin (extChartAt I p ∘ γ) S t) (alongChart I γ p X t))) S t

theorem ParallelAt.localize (h : ParallelAt I γ S X t)
    (he : ∀ᶠ s in 𝓝 t, Y s = X s) : ParallelAt I γ S Y t := by
  intro p hp
  have ht : alongChart I γ p Y =ᶠ[𝓝 t] alongChart I γ p X := by
    filter_upwards [he] with s hs
    exact congrArg ((trivAt I p).continuousLinearMapAt ℝ (γ s)) hs
  rw [ht.eq_of_nhds]
  exact (h p hp).congr_of_eventuallyEq (ht.filter_mono nhdsWithin_le_nhds) ht.eq_of_nhds

def joinField (a : ℝ) (X Y : ∀ t, TangentSpace I (γ t)) (u : ℝ) : TangentSpace I (γ u) :=
  if u ≤ a then X u else Y u

theorem ParallelAt.join (h : ParallelAt I γ S X t) (g : ParallelAt I γ S Y t)
    (he : X t = Y t) : ParallelAt I γ S (joinField t X Y) t := by
  intro p hp
  have h₁ (s) (hs : s ≤ t) : alongChart I γ p (joinField t X Y) s = alongChart I γ p X s := by
    simp only [alongChart,joinField,if_pos hs]
  have h₂ (s) (hs : t ≤ s) : alongChart I γ p (joinField t X Y) s = alongChart I γ p Y s := by
    rcases hs.eq_or_lt with rfl|hs
    · simp only [alongChart,joinField,if_pos le_rfl,he]
    · simp only [alongChart,joinField,if_neg hs.not_ge]
  have hx := h p hp
  have hy := g p hp
  rw [← h₁ t le_rfl] at hx
  rw [← h₂ t le_rfl] at hy
  have hu : S ∩ Iic t ∪ S ∩ Ici t = S := by
    rw [← inter_union_distrib_left,Iic_union_Ici,inter_univ]
  refine HasDerivWithinAt.mono (HasDerivWithinAt.union
    ((hx.mono (inter_subset_left (t:=Iic t))).congr (fun s hs => h₁ s hs.2) (h₁ t le_rfl))
    ((hy.mono (inter_subset_left (t:=Ici t))).congr (fun s hs => h₂ s hs.2) (h₂ t le_rfl))) hu.ge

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

theorem parallel_prolong {L : ℝ} (hl : 0 < L)
    (h : ∀ t ∈ Icc 0 L, ∃ U ∈ 𝓝 t, ∀ a ∈ U ∩ Icc 0 L, ∀ v : TangentSpace I (γ a),
      ∃ X : ∀ s, TangentSpace I (γ s), X a = v ∧ ∀ s ∈ U ∩ Icc 0 L, ParallelAt I γ (Icc 0 L) X s)
    (w : TangentSpace I (γ 0)) :
    ∃ X : ∀ s, TangentSpace I (γ s), X 0 = w ∧ ∀ s ∈ Icc 0 L, ParallelAt I γ (Icc 0 L) X s := by
  let R := fun t => ∃ X : ∀ s, TangentSpace I (γ s), X 0 = w ∧
    ∀ s ∈ Icc 0 t, ParallelAt I γ (Icc 0 L) X s
  have h₀ : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  have hr : R 0 := by
    obtain ⟨U,hU,h'⟩ := h 0 h₀
    obtain ⟨X,hX,hp⟩ := h' 0 ⟨mem_of_mem_nhds hU,h₀⟩ w
    refine ⟨X,hX,fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact hp _ ⟨mem_of_mem_nhds hU,h₀⟩
  have hg : ∀ t ∈ Icc 0 L, ∀ᶠ s in 𝓝[Icc 0 L] t, R t ↔ R s := by
    intro t ht
    obtain ⟨U,hU,h'⟩ := h t ht
    obtain ⟨r,hR,hb⟩ := Metric.mem_nhds_iff.mp hU
    let V := ball t r ∩ Icc 0 L
    have hv : V.OrdConnected := ((convex_ball t r).inter (convex_Icc 0 L)).ordConnected
    have hv' : V ⊆ U ∩ Icc 0 L := fun _ ha => ⟨hb ha.1,ha.2⟩
    have hstep : ∀ a ∈ V, ∀ b ∈ V, R a → R b := by
      rintro a ha b hb' ⟨X,hX,hx⟩
      obtain ⟨Y,he,hy⟩ := h' a (hv' ha) (X a)
      refine ⟨joinField a X Y,by simp only [joinField,if_pos ha.2.1,hX],?_⟩
      intro s hs
      rcases lt_trichotomy s a with lt|eq|gt
      · apply (hx s ⟨hs.1,lt.le⟩).localize
        filter_upwards [gt_mem_nhds lt] with u hu
        exact if_pos (le_of_lt (show u < a from hu))
      · subst s
        exact (hx a ⟨hs.1,le_rfl⟩).join (hy a (hv' ha)) he.symm
      · apply (hy s (hv' (hv.out ha hb' ⟨gt.le,hs.2⟩))).localize
        filter_upwards [lt_mem_nhds gt] with u hu
        exact if_neg (not_le.mpr (show a < u from hu))
    have ht' : t ∈ V := ⟨mem_ball_self hR,ht⟩
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hR)] with s hs
    exact ⟨hstep t ht' s ⟨hs.2,hs.1⟩,hstep s ⟨hs.2,hs.1⟩ t ht'⟩
  exact (isPreconnected_Icc.induction₂ (fun a b => R a ↔ R b) hg
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    h₀ (right_mem_Icc.mpr hl.le)).mp hr
end BoundaryArea.LC
end
