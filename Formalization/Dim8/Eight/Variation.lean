import Eight.Exit


attribute [local irreducible] Matrix.detRowAlternating

/-! ## AlongTransport -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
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
end

/-! ## TransportChange -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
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
end

/-! ## SegmentTransport -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 以任意最短弦两端的正规盘补齐相对光滑性，构造整条闭弦上的平行场。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance pathTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem segment_model (hc : (height8.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I8).interior M))
    (ht : t ∈ Icc 0 L) : CurveModel I8 γ (Icc 0 L) t := by
  obtain ⟨g,d,he,r,hr,hrev⟩ := reverse_disk hc (γ t)
  have hk : min L r ∈ Ioc 0 r := ⟨lt_min hl hr,min_le_right _ _⟩
  rcases ht.1.eq_or_lt with h₀|h₀
  · subst t
    have hshort : UnitSegment γ (min L r) := fun s hs u hv =>
      hu s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ u ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
    obtain ⟨w,hw⟩ := hrev _ hk γ hshort rfl
    let f := fun s : ℝ => s • w
    have hf : f 0 = 0 := zero_smul _ _
    refine ⟨g,d.e ∘ f,he,?_,?_,?_⟩
    · rw [Function.comp_apply,hf,d.germ.origin]; exact d.metric
    · apply ContDiffAt.comp _ _ (show ContDiffAt ℝ 2 f 0 by unfold f; fun_prop)
      rw [hf]; exact d.smooth
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk.1)]
        with s hs h
      exact hw s ⟨hs.1,le_of_lt h⟩
  rcases ht.2.eq_or_lt with h₁|h₁
  · subst t
    have hshort := hu.backwards le_rfl (min_le_left L r)
    obtain ⟨w,hw⟩ := hrev _ hk _ hshort (by simp)
    let f := fun s : ℝ => (L-s) • w
    have hf : f L = 0 := by simp [f]
    refine ⟨g,d.e ∘ f,he,?_,?_,?_⟩
    · rw [Function.comp_apply,hf,d.germ.origin]; exact d.metric
    · apply ContDiffAt.comp _ _ (show ContDiffAt ℝ 2 f L by unfold f; fun_prop)
      rw [hf]; exact d.smooth
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (sub_lt_self L hk.1))] with s hs h
      have hsr : L-s ∈ Icc 0 (min L r) :=
        ⟨sub_nonneg.mpr hs.2,(sub_lt_comm.mp (show L-min L r < s from h)).le⟩
      simpa only [sub_sub_cancel] using hw _ hsr
  exact ⟨metricIn I8 (γ t),extChartAt I8 (γ t) ∘ γ,fun _ _ => rfl,
    interiorMetric I8 (hi ⟨h₀,h₁⟩),(segment_geodesic hu ⟨h₀,h₁⟩ hi).2.2.2,EventuallyEq.rfl⟩

theorem transport_segment (hc : (height8.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I8).interior M))
    (w : TangentSpace I8 (γ 0)) :
    ∃ X : ∀ s, TangentSpace I8 (γ s), X 0 = w ∧ ∀ s ∈ Icc 0 L, ParallelAt I8 γ (Icc 0 L) X s :=
  parallel_prolong hl (fun _ ht =>
    (segment_model hc hl hu hi ht).local_field hu.cont (uniqueDiffOn_Icc hl) ht) w

end BoundaryArea.Eight
end
end

/-! ## SegmentVelocity -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 对任意整弦证明平行场的内积不变、唯一性，以及由单侧速度构造的单位切向量场平行。 -/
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

variable {L : ℝ} {p : M}

theorem along_inner (hp : γ t ∈ (extChartAt I p).source) :
    inner ℝ (X t) (Y t) = metricIn I p (extChartAt I p (γ t))
      (alongChart I γ p X t) (alongChart I γ p Y t) := by
  have h := in_triv hp
  simp only [alongChart,metricIn,(extChartAt I p).left_inv hp,metricAtPoint_apply,liftAt,
    (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) h]

def ParallelTrace (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    (γ : ℝ → M) (L : ℝ) (X : ∀ u, TangentSpace I (γ u)) : Prop :=
  (∀ s ∈ Icc 0 L, ContinuousWithinAt (alongChart I γ (γ s) X) (Icc 0 L) s) ∧
    ∀ s ∈ Ioo 0 L, ParallelAt I γ (Icc 0 L) X s

theorem trace_of_parallel (hx : ∀ s ∈ Icc 0 L, ParallelAt I γ (Icc 0 L) X s) :
    ParallelTrace I γ L X :=
  ⟨fun s hs => (hx s hs (γ s) (mem_extChartAt_source _)).continuousWithinAt,
    fun s hs => hx s (Ioo_subset_Icc_self hs)⟩

theorem ParallelAt.interior [CompleteSpace E] (hx : ParallelAt I γ S X t) (hn : S ∈ 𝓝 t)
    (hp : γ t ∈ (extChartAt I p).source) (hi : γ t ∈ I.interior M) :
    DifferentiableAt ℝ (alongChart I γ p X) t ∧
    covD (metricIn I p) (extChartAt I p ∘ γ) (alongChart I γ p X) t = 0 := by
  have h := (hx p hp).hasDerivAt hn
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hp hi)),
    derivWithin_of_mem_nhds hn] at h
  exact ⟨h.differentiableAt,by rw [covD,along,h.deriv]; exact neg_add_cancel _⟩

theorem CurveModel.inner_cont (hm : CurveModel I γ S t) (hγ : ContinuousWithinAt γ S t)
    (ht : t ∈ S) (hx : ContinuousWithinAt (alongChart I γ (γ t) X) S t)
    (hy : ContinuousWithinAt (alongChart I γ (γ t) Y) S t) :
    ContinuousWithinAt (fun s => inner ℝ (X s) (Y s)) S t := by
  obtain ⟨g,c,he,hg,hc,hf⟩ := hm
  have hk : ContinuousAt (fun s => g (c s)) t := hg.smooth.continuousAt.comp hc.continuousAt
  have ha := (hk.continuousWithinAt.clm_apply hx).clm_apply hy
  have h : (fun s => inner ℝ (X s) (Y s)) =ᶠ[𝓝[S] t] fun s =>
      g (c s) (alongChart I γ (γ t) X s) (alongChart I γ (γ t) Y s) := by
    filter_upwards [hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I:=I) (γ t)),hf] with s hs hs'
    have hp : γ s ∈ (extChartAt I (γ t)).source := hs
    rw [along_inner hp,← hs',he (show (extChartAt I (γ t) ∘ γ) s ∈ range I from mem_range_self _)]
    rfl
  exact ha.congr_of_eventuallyEq h (h.eq_of_nhdsWithin ht)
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

variable {L : ℝ}

theorem trace_pairing (hm : ∀ s ∈ Icc 0 L, CurveModel I γ (Icc 0 L) s)
    (hγ : ContinuousOn γ (Icc 0 L)) (hi : MapsTo γ (Ioo 0 L) (I.interior M))
    (hx : ParallelTrace I γ L X) (hy : ParallelTrace I γ L Y) (ht : t ∈ Icc 0 L) :
    inner ℝ (X t) (Y t) = inner ℝ (X 0) (Y 0) := by
  haveI := FiniteDimensional.complete ℝ E
  let f := fun s => inner ℝ (X s) (Y s)
  have hc : ContinuousOn f (Icc 0 L) := fun s hs =>
    (hm s hs).inner_cont (hγ s hs) hs (hx.1 s hs) (hy.1 s hs)
  have hd : ∀ s ∈ Ioo 0 L, HasDerivAt f 0 s := by
    intro s hs
    have hn : Icc 0 L ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hp : γ s ∈ (extChartAt I (γ s)).source := mem_extChartAt_source _
    obtain ⟨h₁,h₂⟩ := (hx.2 s hs).interior hn hp (hi hs)
    obtain ⟨h₃,h₄⟩ := (hy.2 s hs).interior hn hp (hi hs)
    obtain ⟨_,c,_,_,h₅,h₆⟩ := hm s (Ioo_subset_Icc_self hs)
    rw [nhdsWithin_eq_nhds.mpr hn] at h₆
    have h₈ : DifferentiableAt ℝ (extChartAt I (γ s) ∘ γ) s :=
      (h₅.differentiableAt (by norm_num)).congr_of_eventuallyEq h₆
    have h₈ := metric_along (c:=extChartAt I (γ s) ∘ γ) (interiorMetric I (p:=γ s) (hi hs)) h₈ h₁ h₃
    simp only [h₂,h₄,map_zero,ContinuousLinearMap.zero_apply,add_zero] at h₈
    apply h₈.congr_of_eventuallyEq
    filter_upwards [(hγ.continuousAt hn).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I:=I) (γ s))] with r hr
    exact along_inner (X:=X) (Y:=Y) (show γ r ∈ (extChartAt I (γ s)).source from hr)
  rcases ht.1.eq_or_lt with h|h
  · rw [h]
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) (fun _ h => hd _ (Ioo_subset_Ioo le_rfl ht.2 h))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

theorem trace_unique (hm : ∀ s ∈ Icc 0 L, CurveModel I γ (Icc 0 L) s)
    (hγ : ContinuousOn γ (Icc 0 L)) (hi : MapsTo γ (Ioo 0 L) (I.interior M))
    (hx : ParallelTrace I γ L X) (hy : ParallelTrace I γ L Y)
    (he : X 0 = Y 0) (ht : t ∈ Icc 0 L) : X t = Y t := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,trace_pairing hm hγ hi hx hx ht,
    trace_pairing hm hγ hi hx hy ht,trace_pairing hm hγ hi hy hx ht,
    trace_pairing hm hγ hi hy hy ht,he,sub_self]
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

omit [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem velocity_components {p : M} (hp : γ t ∈ (extChartAt I p).source)
    (hγ : ContinuousWithinAt γ S t) (hs : UniqueDiffWithinAt ℝ S t)
    (hv : DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) S t) :
    alongChart I γ p (fun s => liftAt I (γ s) (γ s)
      (derivWithin (extChartAt I (γ s) ∘ γ) S s)) t =
      derivWithin (extChartAt I p ∘ γ) S t := by
  have ht : γ t ∈ (extChartAt I (γ t)).source := mem_extChartAt_source _
  rw [(curve_change ht hp hγ hv.hasDerivWithinAt).derivWithin hs,chart_components ht hp]
  congr 1
  exact (trivAt I (γ t)).continuousLinearMapAt_symmL (R:=ℝ) (in_triv ht) _

def curveVelocity (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (γ : ℝ → M) (S : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  liftAt I (γ t) (γ t) (derivWithin (extChartAt I (γ t) ∘ γ) S t)

theorem CurveModel.derivative (h : CurveModel I γ S t) (ht : t ∈ S) :
    DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) S t := by
  obtain ⟨_,c,_,_,hc,he⟩ := h
  exact (hc.differentiableAt (by norm_num)).differentiableWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin ht)

theorem velocity_cont (hγ : ContinuousOn γ S) (hs : UniqueDiffOn ℝ S) (ht : t ∈ S)
    (hm : ∀ s ∈ S, CurveModel I γ S s) :
    ContinuousWithinAt (alongChart I γ (γ t) (curveVelocity I γ S)) S t := by
  obtain ⟨g,c,_,_,hc,he⟩ := hm t ht
  have hd : ContinuousAt (deriv c) t :=
    (hc.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  have hn : alongChart I γ (γ t) (curveVelocity I γ S) =ᶠ[𝓝[S] t] deriv c := by
    filter_upwards [self_mem_nhdsWithin,(hγ t ht).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I:=I) (γ t)),mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)),
      mem_nhdsWithin_of_mem_nhds (hc.eventually (by norm_num))] with s h₀ h₁ h₂ h₃
    have hp : γ s ∈ (extChartAt I (γ t)).source := h₁
    have he' : (extChartAt I (γ t) ∘ γ) =ᶠ[𝓝[S] s] c := eventually_nhdsWithin_iff.mpr h₂
    exact (velocity_components hp (hγ s h₀) (hs s h₀) ((hm s h₀).derivative h₀)).trans
      (((h₃.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
        he' (he'.eq_of_nhdsWithin h₀)).derivWithin (hs s h₀))
  exact hd.continuousWithinAt.congr_of_eventuallyEq hn (hn.eq_of_nhdsWithin ht)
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

variable {L : ℝ}

omit [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem velocity_eq {V : ∀ s, TangentSpace I (γ s)}
    (hv : HasDerivAt (extChartAt I (γ t) ∘ γ) (alongChart I γ (γ t) V t) t)
    (ht : S ∈ 𝓝 t) : curveVelocity I γ S t = V t := by
  rw [curveVelocity,derivWithin_of_mem_nhds ht,hv.deriv]
  exact (trivAt I (γ t)).symmL_continuousLinearMapAt (R:=ℝ)
    (in_triv (mem_extChartAt_source _)) _

theorem velocity_trace [CompleteSpace E] (hl : 0 < L)
    (hγ : ContinuousOn γ (Icc 0 L))
    (hm : ∀ s ∈ Icc 0 L, CurveModel I γ (Icc 0 L) s)
    (hi : MapsTo γ (Ioo 0 L) (I.interior M))
    (hv : ∀ s ∈ Ioo 0 L, InCharts I γ (fun u => mfderiv 𝓘(ℝ) I γ u 1) s) :
    ParallelTrace I γ L (curveVelocity I γ (Icc 0 L)) := by
  refine ⟨fun _ ht => velocity_cont hγ (uniqueDiffOn_Icc hl) ht hm,?_⟩
  intro t ht
  have hn : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  let V := fun u => mfderiv 𝓘(ℝ) I γ u 1
  have he : ∀ᶠ u in 𝓝 t, curveVelocity I γ (Icc 0 L) u = V u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact velocity_eq (V:=V) (hv u hu (γ u) (mem_extChartAt_source _)).1 (Icc_mem_nhds hu.1 hu.2)
  refine ParallelAt.localize ?_ he
  intro p hp
  have ha := hv t ht p hp
  rw [derivWithin_of_mem_nhds hn,ha.1.deriv,
    gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hp (hi ht)))]
  exact ha.2.hasDerivWithinAt
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance parallelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I8).interior M))

include hc hl hu hi in
theorem segment_velocity :
    (∀ s ∈ Icc 0 L, ParallelAt I8 γ (Icc 0 L) (curveVelocity I8 γ (Icc 0 L)) s) ∧
    (∀ s ∈ Icc 0 L, ‖curveVelocity I8 γ (Icc 0 L) s‖ = 1) ∧
    (∀ s ∈ Ioo 0 L, curveVelocity I8 γ (Icc 0 L) s = mfderiv 𝓘(ℝ) I8 γ s 1) := by
  let V := curveVelocity I8 γ (Icc 0 L)
  have hmodel := fun s hs => segment_model hc hl hu hi (t:=s) hs
  have hp := velocity_trace hl hu.cont hmodel hi (fun s hs => (segment_geodesic hu hs hi).1)
  have hvel (s) (hs : s ∈ Ioo 0 L) : V s = mfderiv 𝓘(ℝ) I8 γ s 1 :=
    velocity_eq (V:=fun u => mfderiv 𝓘(ℝ) I8 γ u 1)
      ((segment_geodesic hu hs hi).1 _ (mem_extChartAt_source (γ s))).1 (Icc_mem_nhds hs.1 hs.2)
  refine ⟨?_,?_,hvel⟩
  · obtain ⟨Y,hy,hy'⟩ := transport_segment hc hl hu hi (V 0)
    have he (s) (hs : s ∈ Icc 0 L) : V s = Y s :=
      trace_unique hmodel hu.cont hi hp (trace_of_parallel hy') hy.symm hs
    intro s hs q hq
    have h : EqOn (alongChart I8 γ q V) (alongChart I8 γ q Y) (Icc 0 L) :=
      fun a ha => congrArg _ (he a ha)
    rw [show alongChart I8 γ q (curveVelocity I8 γ (Icc 0 L)) s = _ from h hs]
    exact (hy' s hs q hq).congr (fun a ha => h ha) (h hs)
  · intro s hs
    have ha : L/2 ∈ Ioo 0 L := ⟨half_pos hl,half_lt_self hl⟩
    have hh := (trace_pairing hmodel hu.cont hi hp hp hs).trans
      (trace_pairing hmodel hu.cont hi hp hp (Ioo_subset_Icc_self ha)).symm
    unfold V at hvel
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hvel _ ha,
      (segment_geodesic hu ha hi).2.2.1] at hh
    exact (sq_eq_one_iff.mp hh).resolve_right (by linarith [norm_nonneg (curveVelocity I8 γ (Icc 0 L) s)])
end BoundaryArea.Eight
end
end

/-! ## ChordFrame -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 整条闭弦的平行正交标架与真实径向曲率矩阵。允许指定起点横向基。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance framePathTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

structure ChordFrame (γ : ℝ → M) (L : ℝ) where
  length : 0 < L
  unit : UnitSegment γ L
  inside : MapsTo γ (Ioo 0 L) ((I8).interior M)
  vec : Fin 8 → ∀ s, TangentSpace I8 (γ s)
  tangent : ∀ s, vec 0 s = curveVelocity I8 γ (Icc 0 L) s
  actual : ∀ s ∈ Ioo 0 L, vec 0 s = mfderiv 𝓘(ℝ) I8 γ s 1
  parallel : ∀ i, ∀ s ∈ Icc 0 L, ParallelAt I8 γ (Icc 0 L) (vec i) s
  ortho : ∀ s ∈ Icc 0 L, Orthonormal ℝ (fun i => vec i s)

theorem frame_of_initial (hc : (height8.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I8).interior M))
    (e : Fin 7 → TangentSpace I8 (γ 0))
    (ho : Orthonormal ℝ (Fin.cons (curveVelocity I8 γ (Icc 0 L) 0) e :
      Fin 8 → TangentSpace I8 (γ 0))) :
    ∃ F : ChordFrame γ L, ∀ i : Fin 7, F.vec i.succ 0 = e i := by
  let V := curveVelocity I8 γ (Icc 0 L)
  obtain ⟨hp,_,hv⟩ := segment_velocity hc hl hu hi
  choose X hx hx' using fun i => transport_segment hc hl hu hi (e i)
  let B : Fin 8 → ∀ s, TangentSpace I8 (γ s) := Fin.cons V X
  have hb (i : Fin 8) (s) (hs : s ∈ Icc 0 L) : ParallelAt I8 γ (Icc 0 L) (B i) s := by
    cases i using Fin.cases with
    | zero => exact hp s hs
    | succ i => simpa only [B,Fin.cons_succ] using hx' i s hs
  have h₀ (i : Fin 8) : B i 0 = (Fin.cons (V 0) e : Fin 8 → TangentSpace I8 (γ 0)) i := by
    cases i using Fin.cases <;> simp [B,hx]
  have horth (s) (hs : s ∈ Icc 0 L) : Orthonormal ℝ (fun i => B i s) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have h := trace_pairing (fun t ht => segment_model hc hl hu hi (t:=t) ht) hu.cont hi
      (trace_of_parallel (hb i)) (trace_of_parallel (hb j)) hs
    rw [h₀,h₀] at h
    exact h.trans (orthonormal_iff_ite.mp ho i j)
  exact ⟨⟨hl,hu,hi,B,fun _ => rfl,hv,hb,horth⟩,fun i => by simpa only [Fin.cons_succ] using h₀ i.succ⟩

theorem frame_on_segment (hc : (height8.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I8).interior M)) :
    Nonempty (ChordFrame γ L) := by
  haveI : FiniteDimensional ℝ (TangentSpace I8 (γ 0)) :=
    FiniteDimensional.of_injective (coframe I8 (γ 0)).toLinearEquiv.toLinearMap (coframe I8 (γ 0)).injective
  have hd : Module.finrank ℝ (TangentSpace I8 (γ 0)) = 7 + 1 :=
    (coframe I8 (γ 0)).toLinearEquiv.finrank_eq.trans (by simp)
  obtain ⟨e,he⟩ := complete_direction ((segment_velocity hc hl hu hi).2.1 0
    (left_mem_Icc.mpr hl.le)) hd
  exact ⟨(frame_of_initial hc hl hu hi e he).choose⟩
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance sectionTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordFrame
variable (b : ChordFrame γ L)

def K (s : ℝ) : Mat 7 := fun i j =>
  inner ℝ (operator I8 (γ s) (b.vec 0 s) (b.vec j.succ s)) (b.vec i.succ s)

omit [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
theorem represents (ht : t ∈ Icc 0 L) : (ofMetric I8 M).represents (γ t) (b.K t) :=
  ⟨fun i => b.vec i t,b.ortho t ht,fun _ _ => rfl⟩

omit [IsRiemannianManifold I8 M] in
theorem symmetric (ht : t ∈ Icc 0 L) : (b.K t)ᵀ = b.K t :=
  matrix_sym (b.represents ht)

omit [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
theorem trace_nonneg (hr : RicciSign I8 M) (ht : t ∈ Icc 0 L) : 0 ≤ (b.K t).trace :=
  Curvature.trace hr (b.represents ht)

end ChordFrame

theorem Hits.frame {p x : (I8).boundary M} {A : Polar (Space 8) p} {u : Dir}
    (h : Hits A.toFlow u x) (hc : (height8.boundaryForm M).lower 1) :
    Nonempty (ChordFrame (fun s => A.F (s • (u:Space 8))) (2*half (p,x))) := by
  rw [Shot.length_eq]
  exact frame_on_segment hc h.1 h.unit fun _ hs =>
    (beam_inside (A:=A) (θ:=u) (wall_short hc) h.1 h.2.1 hs).2

variable [CompactSpace M]

theorem regular_frame (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M) (u : Dir) (hu : u ∈ regularDirs (exitMatrix hc c) p) :
    Nonempty (ChordFrame (fun s => (polarAt hc c p).F (s • (u:Space 8)))
      (2*half (p,landing hc c (exitMatrix hc c) p u))) :=
  ((naturalCoordinates hc c).actual_hit hc c p hu).frame hc
end BoundaryArea.Eight
end
end

/-! ## ChordCurvature -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 真实平行标架中径向曲率矩阵在闭弦上的一阶正则性，包括边界两端。 -/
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

theorem within_one_of_rate {f v : ℝ → E} (ht : t ∈ S)
    (h : ∀ᶠ s in 𝓝[S] t, HasDerivWithinAt f (v s) S s ∧ ContinuousWithinAt v S s) :
    ContDiffWithinAt ℝ 1 f S t := by
  let U := {s | HasDerivWithinAt f (v s) S s ∧ ContinuousWithinAt v S s}
  have hu : U ∈ 𝓝[S] t := h
  let W := fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (v s)
  have hc : ContinuousOn W (S ∩ U) := by
    intro s hs
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.continuousAt.comp_continuousWithinAt
      hs.2.2).mono inter_subset_left
  have h₀ : S ∩ U ∈ 𝓝[insert t S] t := by
    rw [insert_eq_of_mem ht]
    exact inter_mem self_mem_nhdsWithin hu
  apply (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n:=0) (by simp)).mpr
  exact ⟨S ∩ U,h₀,by simp,W,fun _ hs => hs.2.1.mono inter_subset_left,
    (contDiffOn_zero.mpr hc) _ ⟨ht,mem_of_mem_nhdsWithin ht hu⟩⟩

theorem parallel_smooth [FiniteDimensional ℝ E] (ht : t ∈ S)
    (hγ : ContinuousWithinAt γ S t) (hs : UniqueDiffOn ℝ S)
    (hm : CurveModel I γ S t) (hx : ∀ s ∈ S, ParallelAt I γ S X s) :
    ContDiffWithinAt ℝ 1 (alongChart I γ (γ t) X) S t := by
  obtain ⟨g,c,he,hg,hc,hf⟩ := hm
  let φ := extChartAt I (γ t)
  let W := alongChart I γ (γ t) X
  let v := fun r => -gamma g (c r) (deriv c r) (W r)
  apply within_one_of_rate (v:=v) ht
  filter_upwards [self_mem_nhdsWithin,hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds
    (I:=I) (γ t)),mem_nhdsWithin_of_mem_nhds (hc.eventually (by norm_num)),
    mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hf)),
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually hg.eventually)] with r hr hp h₀ h₁ h₂
  have ha : (φ ∘ γ) =ᶠ[𝓝[S] r] c := eventually_nhdsWithin_iff.mpr h₁
  have hb : extChartAt I (γ t) (γ r) = c r := ha.eq_of_nhdsWithin hr
  have h₃ := hx r hr _ (show γ r ∈ φ.source from hp)
  have hd := ((h₀.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    ha hb).derivWithin (hs r hr)
  have h₄ := gamma_extension (x:=extChartAt I (γ t) (γ r)) he I.uniqueDiffOn (mem_range_self _)
    (by rw [hb]; exact h₂)
  rw [h₄,hb,hd] at h₃
  have h₅ : ContinuousAt (deriv c) r :=
    (h₀.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  exact ⟨h₃,(((h₂.regular.continuousAt.comp h₀.continuousAt).clm_apply h₅).continuousWithinAt.clm_apply
    h₃.continuousWithinAt).neg⟩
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

theorem radial_pair_chart (hp : γ t ∈ (extChartAt I p).source)
    (V X Y : ∀ s, TangentSpace I (γ s)) :
    inner ℝ (operator I (γ t) (V t) (X t)) (Y t) =
      metricIn I p (extChartAt I p (γ t))
        (curvatureOn (metricIn I p) (range I) (extChartAt I p (γ t))
          (alongChart I γ p X t) (alongChart I γ p V t) (alongChart I γ p V t))
        (alongChart I γ p Y t) := by
  have h (W : ∀ s, TangentSpace I (γ s)) :
      liftAt I p (γ t) (alongChart I γ p W t) = W t :=
    (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hp) _
  have he := riemann_in_chart hp (alongChart I γ p X t) (alongChart I γ p V t)
    (alongChart I γ p V t)
  rw [h,h,← operator_riemann] at he
  generalize curvatureOn (metricIn I p) (range I) (extChartAt I p (γ t))
    (alongChart I γ p X t) (alongChart I γ p V t) (alongChart I γ p V t) = u at he ⊢
  rw [he,metricIn,(extChartAt I p).left_inv hp,metricAtPoint_apply,h]

omit [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)] in
theorem radial_pair_c1
    {g : E → Form E} (he : EqOn g (metricIn I (γ t)) (range I))
    (hg : MetricAt g (extChartAt I (γ t) (γ t)))
    (hd : ContDiffAt ℝ 3 g (extChartAt I (γ t) (γ t)))
    (hc : ContDiffWithinAt ℝ 1 (extChartAt I (γ t) ∘ γ) S t)
    {U B C : ℝ → E} (hu : ContDiffWithinAt ℝ 1 U S t)
    (hb : ContDiffWithinAt ℝ 1 B S t) (hk : ContDiffWithinAt ℝ 1 C S t) :
    ContDiffWithinAt ℝ 1 (fun r =>
      let x := extChartAt I (γ t) (γ r)
      metricIn I (γ t) x (curvatureOn (metricIn I (γ t)) (range I) x (B r) (U r) (U r)) (C r)) S t := by
  let c := extChartAt I (γ t) ∘ γ
  have hΓ : ContDiffAt ℝ 2 (gamma g) (c t) := gamma_order hg.pos (by norm_num; exact hd)
  have h₁ := (hΓ.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp_contDiffWithinAt t hc
  have h₂ := (hΓ.fderiv_right (m:=1) (by norm_num)).comp_contDiffWithinAt t hc
  have h₃ := (hd.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)).comp_contDiffWithinAt t hc
  have hR := (((h₂.clm_apply hb).clm_apply hu).clm_apply hu).add
    ((h₁.clm_apply hb).clm_apply ((h₁.clm_apply hu).clm_apply hu))
  have hT := (((h₂.clm_apply hu).clm_apply hb).clm_apply hu).add
    ((h₁.clm_apply hu).clm_apply ((h₁.clm_apply hb).clm_apply hu))
  have hf : ContDiffWithinAt ℝ 1 (fun r => g (c r)
    (curvatureForm (gamma g (c r)) (fderiv ℝ (gamma g) (c r)) (B r) (U r) (U r)) (C r)) S t :=
    (h₃.clm_apply (hR.sub hT)).clm_apply hk
  have hp : ∀ᶠ r in 𝓝[S] t, MetricAt g (c r) := hc.continuousWithinAt.eventually hg.eventually
  have hh r (hr : MetricAt g (c r)) : metricIn I (γ t) (c r)
      (curvatureOn (metricIn I (γ t)) (range I) (c r) (B r) (U r) (U r)) (C r) =
      g (c r) (curvatureForm (gamma g (c r)) (fderiv ℝ (gamma g) (c r)) (B r) (U r) (U r)) (C r) := by
    have hm : c r ∈ range I := mem_range_self _
    rw [curvature_extension he I.uniqueDiffOn hm hr,he hm]
  exact hf.congr_of_eventuallyEq (hp.mono hh) (hh t hg)
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance KpathTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

omit [IsRiemannianManifold I8 M] in
theorem metric_germ_six (p : M) : ∃ G, EqOn G (metricIn I8 p) (range I8) ∧
    MetricAt G (extChartAt I8 p p) ∧ ContDiffAt ℝ 3 G (extChartAt I8 p p) := by
  by_cases hp : p ∈ (I8).interior M
  · exact ⟨_,fun _ _ => rfl,interiorMetric I8 hp,
      (metricIn_order (k:=3) I8 p).contDiffAt (mem_interior_iff_mem_nhds.mp hp)⟩
  have hq : p ∈ (I8).boundary M := by rwa [← ModelWithCorners.compl_interior]
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) (⟨p,hq⟩ : (I8).boundary M)
  exact ⟨g,he,hm,by simpa using hg⟩

namespace ChordFrame
variable (b : ChordFrame γ L)

theorem K_smooth (hc : (height8.boundaryForm M).lower 1) (i j : Fin 7) :
    ContDiffOn ℝ 1 (fun s => b.K s i j) (Icc 0 L) := by
  intro t ht
  have hp : γ t ∈ (extChartAt I8 (γ t)).source := mem_extChartAt_source _
  obtain ⟨g,he,hg,hd⟩ := metric_germ_six (γ t)
  have hm := segment_model hc b.length b.unit b.inside ht
  have hW (k : Fin 8) := parallel_smooth ht (b.unit.cont t ht)
    (uniqueDiffOn_Icc b.length) hm (b.parallel k)
  obtain ⟨_,c,_,_,h₀,h₁⟩ := hm
  have h₂ : ContDiffWithinAt ℝ 1 (extChartAt I8 (γ t) ∘ γ) (Icc 0 L) t :=
    ((h₀.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt).congr_of_eventuallyEq
      h₁ (h₁.eq_of_nhdsWithin ht)
  apply (radial_pair_c1 he hg hd h₂ (hW 0) (hW j.succ) (hW i.succ)).congr_of_eventuallyEq
  · filter_upwards [(b.unit.cont t ht).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I:=I8) (γ t))] with s hs
    exact radial_pair_chart (show γ s ∈ (extChartAt I8 (γ t)).source from hs)
      (b.vec 0) (b.vec j.succ) (b.vec i.succ)
  · exact radial_pair_chart hp (b.vec 0) (b.vec j.succ) (b.vec i.succ)
end ChordFrame
end BoundaryArea.Eight
end
end

/-! ## SegmentLinear -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 闭区间上的原函数、C¹ 延拓和线性初值问题的整体解。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem primitive_Icc {f v : ℝ → ℝ} (hc : Continuous v)
    (hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt f (v t) (Icc 0 L) t) :
    ∃ g : ℝ → ℝ, (∀ t, HasDerivAt g (v t) t) ∧ EqOn g f (Icc 0 L) := by
  let g := fun t => f 0 + ∫ s in (0:ℝ)..t, v s
  have hg (t) : HasDerivAt g (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f 0)
  refine ⟨g,hg,?_⟩
  have h₀ : g 0 = f 0 := by simp [g]
  have hh : ContinuousOn (fun s => g s - f s) (Icc 0 L) := fun s hs =>
    (hg s).continuousAt.continuousWithinAt.sub (hd s hs).continuousWithinAt
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · exact h ▸ h₀
  have hu : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u => g u - f u) 0 s := by
    intro s hs
    have hm := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2 hs
    simpa only [sub_self] using (hg s).fun_sub
      ((hd s (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2))
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (hh.mono (Icc_subset_Icc le_rfl ht.2)) hu
  have he' := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne'
  simp only [h₀,sub_self,sub_zero] at he'
  exact sub_eq_zero.mp he'

theorem extend_Icc {f : ℝ → ℝ} (hl : 0 < L) (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (Icc 0 L) := by
  let d := derivWithin f (Icc 0 L)
  let p := fun t => max 0 (min t L)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hc : Continuous (d ∘ p) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl).comp_continuous hp
      (fun _ => ⟨le_max_left _ _,max_le hl.le (min_le_right _ _)⟩)
  obtain ⟨g,hg,he⟩ := primitive_Icc (L:=L) (f:=f) hc (by
    intro t ht
    have ht' : p t = t := by simp only [p,min_eq_left ht.2,max_eq_right ht.1]
    rw [Function.comp_apply,ht']
    exact (hf.differentiableOn le_rfl t ht).hasDerivWithinAt)
  refine ⟨g,contDiff_one_iff_deriv.mpr ⟨fun t => (hg t).differentiableAt,?_⟩,he⟩
  rw [show deriv g = d ∘ p from funext fun t => (hg t).deriv]
  exact hc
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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem linear_on_Icc {A : ℝ → E →L[ℝ] E} (hl : 0 < L)
    (ha : ContDiff ℝ 1 A) (w : E) :
    ∃ X : ℝ → E, X 0 = w ∧ ∀ s ∈ Icc 0 L, HasDerivAt X (A s (X s)) s := by
  have h (t : ℝ) (_ : t ∈ Icc 0 L) := propagator_local (ha.contDiffAt (x:=t))
  let R := fun t => ∃ X : ℝ → E, X 0 = w ∧
    ∀ s ∈ Icc 0 t, HasDerivAt X (A s (X s)) s
  have h₀ : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  have hr : R 0 := by
    obtain ⟨U,hU,h'⟩ := h 0 h₀
    obtain ⟨X,hX,hp⟩ := h' 0 (mem_of_mem_nhds hU) w
    refine ⟨X,hX,fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact hp _ (mem_of_mem_nhds hU)
  have hg : ∀ t ∈ Icc 0 L, ∀ᶠ s in 𝓝[Icc 0 L] t, R t ↔ R s := by
    intro t ht
    obtain ⟨U,hU,h'⟩ := h t ht
    obtain ⟨r,hR,hb⟩ := Metric.mem_nhds_iff.mp hU
    let V := ball t r ∩ Icc 0 L
    have hv : V.OrdConnected := ((convex_ball t r).inter (convex_Icc 0 L)).ordConnected
    have hv' : V ⊆ U := fun _ ha => hb ha.1
    have hstep : ∀ a ∈ V, ∀ b ∈ V, R a → R b := by
      rintro a ha b hb' ⟨X,hX,hx⟩
      obtain ⟨Y,he,hy⟩ := h' a (hv' ha) (X a)
      let Z := fun s => if s ≤ a then X s else Y s
      refine ⟨Z,by simp only [Z,if_pos ha.2.1,hX],?_⟩
      intro s hs
      rcases lt_trichotomy s a with lt|eq|gt
      · have he' : Z =ᶠ[𝓝 s] X := by
          filter_upwards [gt_mem_nhds lt] with u hu
          exact if_pos (le_of_lt (show u < a from hu))
        rw [he'.eq_of_nhds]
        exact (hx s ⟨hs.1,lt.le⟩).congr_of_eventuallyEq he'
      · subst s
        have hae : Z a = X a := if_pos le_rfl
        rw [hae]
        have h₁ : HasDerivWithinAt Z (A a (X a)) (Iic a) a :=
          (hx a ⟨hs.1,le_rfl⟩).hasDerivWithinAt.congr (fun _ hu => if_pos hu) hae
        have h₂ : HasDerivWithinAt Z (A a (X a)) (Ici a) a := by
          rw [← he]
          refine (hy a (hv' ha)).hasDerivWithinAt.congr (fun u hu => ?_) (hae.trans he.symm)
          rcases (show a ≤ u from hu).eq_or_lt with rfl|hu
          · exact hae.trans he.symm
          · exact if_neg hu.not_ge
        exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      · have he' : Z =ᶠ[𝓝 s] Y := by
          filter_upwards [lt_mem_nhds gt] with u hu
          exact if_neg (not_le.mpr (show a < u from hu))
        rw [he'.eq_of_nhds]
        exact (hy s (hv' (hv.out ha hb' ⟨gt.le,hs.2⟩))).congr_of_eventuallyEq he'
    have ht' : t ∈ V := ⟨mem_ball_self hR,ht⟩
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hR)] with s hs
    exact ⟨hstep t ht' s ⟨hs.2,hs.1⟩,hstep s ⟨hs.2,hs.1⟩ t ht'⟩
  exact (isPreconnected_Icc.induction₂ (fun a b => R a ↔ R b) hg
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    h₀ (right_mem_Icc.mpr hl.le)).mp hr
end BoundaryArea.LC
end
end

/-! ## SegmentJacobi -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 分块一阶系统构造闭弦上的 Jacobi 矩阵与三阶延拓。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

abbrev Phase (m : ℕ) := Coeff m × Coeff m

def phaseLin (B : ℝ × (Fin m → Fin m → ℝ)) : Phase m →ₗ[ℝ] Phase m where
  toFun z := (B.1 • z.2, -((Matrix.of B.2) *ᵥ z.1))
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, mulVec_add, neg_add]
    rfl
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply,
      ← smul_neg, smul_comm B.1 r]
    rfl

def phaseCoeff : ℝ × (Fin m → Fin m → ℝ) →ₗ[ℝ] Phase m →L[ℝ] Phase m where
  toFun B := (phaseLin B).toContinuousLinearMap
  map_add' B C := by
    apply ContinuousLinearMap.ext
    intro z
    change ((B.1+C.1) • z.2, -((Matrix.of B.2 + Matrix.of C.2) *ᵥ z.1)) =
      (B.1 • z.2 + C.1 • z.2, -((Matrix.of B.2) *ᵥ z.1) + -((Matrix.of C.2) *ᵥ z.1))
    rw [add_smul,add_mulVec,neg_add]
  map_smul' r B := by
    apply ContinuousLinearMap.ext
    intro z
    change ((r*B.1) • z.2, -((r • Matrix.of B.2) *ᵥ z.1)) =
      (r • B.1 • z.2, r • -((Matrix.of B.2) *ᵥ z.1))
    rw [MulAction.mul_smul,smul_mulVec,smul_neg]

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem solve_phase (hl : 0 < L) {K : ℝ → Mat m}
    (hk : ∀ i j, ContDiffOn ℝ 1 (fun t => K t i j) (Icc 0 L)) :
    ∃ J V : ℝ → Mat m, J 0 = 0 ∧ V 0 = 1 ∧
      ∀ s ∈ Icc 0 L, MD J (V s) s ∧ MD V (-(K s * J s)) s := by
  choose B hB he using fun i j => extend_Icc hl (hk i j)
  let A := fun s => phaseCoeff (1, fun i j => B i j s)
  have hA : ContDiff ℝ 1 A :=
    phaseCoeff.toContinuousLinearMap.contDiff.comp
      (contDiff_const.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hB i j))
  choose Q hQ hd using fun j : Fin m =>
    linear_on_Icc hl hA (0,fun i => (1 : Mat m) i j)
  let J : ℝ → Mat m := fun s i j => (Q j s).1 i
  let V : ℝ → Mat m := fun s i j => (Q j s).2 i
  refine ⟨J,V,Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_,?_⟩
  · simp [J,hQ]
  · simp [V,hQ]
  intro s hs
  have hs' (j : Fin m) : HasDerivAt (Q j) ((Q j s).2, -(K s *ᵥ (Q j s).1)) s := by
    have h := hd j s hs
    change HasDerivAt (Q j) ((1:ℝ) • (Q j s).2,
      -((Matrix.of fun i k => B i k s) *ᵥ (Q j s).1)) s at h
    rw [one_smul,show (Matrix.of fun i k => B i k s) = K s from
      Matrix.ext fun i k => he i k hs] at h
    exact h
  constructor
  · intro i j
    have h : HasDerivAt (fun t => (Q j t).1) ((Q j s).2) s :=
      (ContinuousLinearMap.fst ℝ (Coeff m) (Coeff m)).hasFDerivAt.comp_hasDerivAt s (hs' j)
    exact hasDerivAt_pi.mp h i
  · intro i j
    have h : HasDerivAt (fun t => (Q j t).2) (-(K s *ᵥ (Q j s).1)) s :=
      (ContinuousLinearMap.snd ℝ (Coeff m) (Coeff m)).hasFDerivAt.comp_hasDerivAt s (hs' j)
    exact hasDerivAt_pi.mp h i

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem jet_Icc {J V W : ℝ → ℝ} (hl : 0 < L)
    (hJ : ∀ s ∈ Icc 0 L, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc 0 L, HasDerivAt V (W s) s)
    (hw : ContDiffOn ℝ 1 W (Icc 0 L)) :
    ∃ j v w z : ℝ → ℝ, (∀ t, HasDerivAt j (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧
      (∀ t, HasDerivAt w (z t) t) ∧ Continuous z ∧
      EqOn j J (Icc 0 L) ∧ EqOn v V (Icc 0 L) ∧ EqOn w W (Icc 0 L) := by
  obtain ⟨w,hw',ew⟩ := extend_Icc hl hw
  obtain ⟨v,hv,ev⟩ := primitive_Icc (L:=L) (f:=V) hw'.continuous (by
    intro s hs
    rw [ew hs]
    exact (hV s hs).hasDerivWithinAt)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  obtain ⟨j,hj,ej⟩ := primitive_Icc (L:=L) (f:=J) hc (by
    intro s hs
    rw [ev hs]
    exact (hJ s hs).hasDerivWithinAt)
  exact ⟨j,v,w,deriv w,hj,hv,fun t => (hw'.differentiable le_rfl t).hasDerivAt,
    hw'.continuous_deriv le_rfl,ej,ev,ew⟩

theorem smooth_pos {J V W : ℝ → ℝ} (hl : 0 < L)
    (hJ : ∀ s ∈ Icc 0 L, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc 0 L, HasDerivAt V (W s) s) :
    ContDiffOn ℝ 1 J (Icc 0 L) := by
  have hu := uniqueDiffOn_Icc hl
  refine (contDiffOn_succ_iff_derivWithin (n:=0) hu).mpr
    ⟨fun s hs => (hJ s hs).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hc : ContinuousOn V (Icc 0 L) :=
    fun s hs => (hV s hs).continuousAt.continuousWithinAt
  exact (contDiffOn_zero.mpr hc).congr fun s hs =>
    (hJ s hs).hasDerivWithinAt.derivWithin (hu s hs)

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

/-- 方程在原来的整个闭区间上成立，区间外仅作 C³ 延拓。 -/
theorem variation_of_curvature (hl : 0 < L) {K : ℝ → Mat m}
    (hk : ∀ i j, ContDiffOn ℝ 1 (fun t => K t i j) (Icc 0 L))
    (hsy : ∀ s ∈ Icc 0 L, (K s)ᵀ = K s) :
    ∃ v : Variation m L, v.K = K := by
  obtain ⟨J,V,h₀,h₁,h⟩ := solve_phase hl hk
  have hj (i j) := smooth_pos (W:=fun s => (-(K s * J s)) i j) (J:=fun s => J s i j)
    (V:=fun s => V s i j) hl (fun s hs => (h s hs).1 i j) (fun s hs => (h s hs).2 i j)
  have hw (i j) : ContDiffOn ℝ 1 (fun s => (-(K s * J s)) i j) (Icc 0 L) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    exact (ContDiffOn.sum (fun k _ => (hk i k).mul (hj k j))).neg
  choose a b c d p using fun i j => jet_Icc (J:=fun s => J s i j)
    (V:=fun s => V s i j) hl (fun s hs => (h s hs).1 i j) (fun s hs => (h s hs).2 i j) (hw i j)
  let A : ℝ → Mat m := fun s i j => a i j s
  let B : ℝ → Mat m := fun s i j => b i j s
  let C : ℝ → Mat m := fun s i j => c i j s
  let D : ℝ → Mat m := fun s i j => d i j s
  have e : EqOn A J (Icc 0 L) := fun _ hs => Matrix.ext fun i j => (p i j).2.2.2.2.1 hs
  have f : EqOn B V (Icc 0 L) := fun _ hs => Matrix.ext fun i j => (p i j).2.2.2.2.2.1 hs
  have hz : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  refine ⟨⟨A,B,C,D,K,fun t i j => (p i j).1 t,fun t i j => (p i j).2.1 t,
    fun t i j => (p i j).2.2.1 t,fun i j => (p i j).2.2.2.1,
    fun i j => (hk i j).continuousOn,(e hz).trans h₀,(f hz).trans h₁,?_,hsy⟩,rfl⟩
  intro t ht
  rw [e ht]
  exact Matrix.ext fun i j => (p i j).2.2.2.2.2.2 ht

end BoundaryArea.LC
end
end

/-! ## ChordFields -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从闭弦初值解到实际切丛中的法 Jacobi 场，含单侧协变导数。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance chordJacobiTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

/-- 整条弦上从径向曲率求解的初值问题。 -/
structure ChordJacobi (γ : ℝ → M) (L : ℝ) extends ChordFrame γ L where
  v : Variation 7 L
  curvature : v.K = toChordFrame.K

theorem ChordFrame.jacobi (b : ChordFrame γ L) (hc : (height8.boundaryForm M).lower 1) :
    ∃ d : ChordJacobi γ L, d.toChordFrame = b := by
  obtain ⟨v,hv⟩ := variation_of_curvature b.length (b.K_smooth hc) (fun _ ht => b.symmetric ht)
  exact ⟨⟨b,v,hv⟩,rfl⟩

theorem regular_jacobi [CompactSpace M] (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M) (u : Dir) (hu : u ∈ regularDirs (exitMatrix hc c) p) :
    Nonempty (ChordJacobi (fun s => (polarAt hc c p).F (s • (u:Space 8)))
      (2*half (p,landing hc c (exitMatrix hc c) p u))) := by
  obtain ⟨b⟩ := regular_frame hc c p u hu
  obtain ⟨d,_⟩ := b.jacobi hc
  exact ⟨d⟩
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frame_ext {e : Fin 8 → E} (ho : Orthonormal ℝ e)
    (hd : Module.finrank ℝ E = 8) {x y : E}
    (h : ∀ i, inner ℝ x (e i) = inner ℝ y (e i)) : x = y := by
  have hs : Submodule.span ℝ (range e) = ⊤ :=
    ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hd])
  have he : ∀ z ∈ Submodule.span ℝ (range e), inner ℝ (x-y) z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; rw [inner_sub_left,h,sub_self]
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul _ _ _ ha => rw [inner_smul_right,ha,mul_zero]
  rw [hs] at he
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp (he _ trivial))

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordFrame
variable (b : ChordFrame γ L)

def lift (s : ℝ) (u : Coeff 7) : TangentSpace I8 (γ s) :=
  ∑ i : Fin 7, u i • b.vec i.succ s

theorem normal (ht : t ∈ Icc 0 L) (u : Coeff 7) :
    inner ℝ (b.lift t u) (b.vec 0 t) = 0 := by
  have ho := orthonormal_iff_ite.mp (b.ortho t ht)
  unfold lift
  rw [sum_inner]
  simp only [real_inner_smul_left,ho,Fin.succ_ne_zero,if_false,mul_zero,Finset.sum_const_zero]

theorem coord (ht : t ∈ Icc 0 L) (u : Coeff 7) (i : Fin 7) :
    inner ℝ (b.lift t u) (b.vec i.succ t) = u i := by
  have ho := orthonormal_iff_ite.mp (b.ortho t ht)
  unfold lift
  rw [sum_inner]
  simp [real_inner_smul_left,ho]

theorem pairing (ht : t ∈ Icc 0 L) (u w : Coeff 7) :
    inner ℝ (b.lift t u) (b.lift t w) = u ⬝ᵥ w := by
  change inner ℝ (b.lift t u) (∑ i : Fin 7, w i • b.vec i.succ t) = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,b.coord ht,mul_comm]

theorem lift_neg (u : Coeff 7) : b.lift t (-u) = - b.lift t u := by simp [lift]

end ChordFrame
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordFrame
variable (b : ChordFrame γ L)

/-- 右端属于 γ(t) 处的实际切空间。在两端都按闭区间取导数。 -/
def HasCovDeriv (γ : ℝ → M) (L : ℝ) (X : ∀ s, TangentSpace I8 (γ s))
    (t : ℝ) (w : TangentSpace I8 (γ t)) : Prop :=
  ∀ p : M, γ t ∈ (extChartAt I8 p).source →
    HasDerivWithinAt (alongChart I8 γ p X)
      ((trivAt I8 p).continuousLinearMapAt ℝ (γ t) w -
        gammaOn (metricIn I8 p) (range I8) (extChartAt I8 p (γ t))
          (derivWithin (extChartAt I8 p ∘ γ) (Icc 0 L) t) (alongChart I8 γ p X t)) (Icc 0 L) t

theorem lift_deriv (ht : t ∈ Icc 0 L) {y : ℝ → Coeff 7} {z : Coeff 7}
    (hy : HasDerivAt y z t) :
    HasCovDeriv γ L (fun s => b.lift s (y s)) t (b.lift t z) := by
  intro p hp
  have h := HasDerivWithinAt.fun_sum (u:=Finset.univ) fun (i : Fin 7) _ =>
    (hasDerivAt_pi.mp hy i).hasDerivWithinAt.smul (b.parallel i.succ t ht p hp)
  simp only [alongChart,Finset.sum_add_distrib,smul_neg,Finset.sum_neg_distrib] at h
  unfold alongChart
  simp only [lift,map_sum,map_smul,sub_eq_add_neg]
  rw [add_comm]
  exact h

end ChordFrame
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

variable {γ : ℝ → M} {L t : ℝ}

local instance jacActualTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordFrame
variable (b : ChordFrame γ L)

theorem radial_action (ht : t ∈ Icc 0 L) (u : Coeff 7) :
    operator I8 (γ t) (b.vec 0 t) (b.lift t u) = b.lift t (b.K t *ᵥ u) := by
  have hd : Module.finrank ℝ (TangentSpace I8 (γ t)) = 8 :=
    (coframe I8 (γ t)).toLinearEquiv.finrank_eq.trans (by simp)
  apply frame_ext (b.ortho t ht) hd
  intro i
  cases i using Fin.cases with
  | zero => rw [b.normal ht,operator_sym,radial_zero,inner_zero_left]
  | succ i =>
    rw [b.coord ht]
    unfold lift
    rw [map_sum,sum_inner]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,real_inner_smul_left,mul_comm]
    rfl

end ChordFrame
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

variable {γ : ℝ → M} {L t : ℝ}

local instance jacSecondTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordJacobi
open ChordFrame
variable (d : ChordJacobi γ L)

def field (u : Coeff 7) (s : ℝ) := d.lift s (d.v.J s *ᵥ u)
def rate (u : Coeff 7) (s : ℝ) := d.lift s (d.v.V s *ᵥ u)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem initial (u : Coeff 7) : d.field u 0 = 0 ∧ d.rate u 0 = d.lift 0 u := by
  simp [field,rate,d.v.zero,d.v.speed,lift]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem transverse (ht : t ∈ Icc 0 L) (u : Coeff 7) :
    inner ℝ (d.field u t) (curveVelocity I8 γ (Icc 0 L) t) = 0 := by
  rw [← d.tangent t]
  exact d.normal ht _

theorem equation (ht : t ∈ Icc 0 L) (u : Coeff 7) :
    HasCovDeriv γ L (d.field u) t (d.rate u t) ∧
    HasCovDeriv γ L (d.rate u) t
      (-(operator I8 (γ t) (curveVelocity I8 γ (Icc 0 L) t) (d.field u t))) := by
  refine ⟨d.lift_deriv ht ((d.v.dJ t).action u),?_⟩
  have h := d.lift_deriv ht ((d.v.dV t).action u)
  rw [d.v.ode t ht,d.curvature,neg_mulVec,← mulVec_mulVec,lift_neg,← d.radial_action ht] at h
  rw [← d.tangent t]
  exact h

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## ParabolicBending -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 沿任意 C¹ 场作二次坐标变分。速度在时间方向只求导一次，能量密度在变分参数方向求导两次。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

def parab (x y z : E) (a : ℝ) := x + a • y + (a^2/2) • z

theorem parab_zero (x y z : E) : parab x y z 0 = x := by simp [parab]

theorem parab_rate (x y z : E) (a : ℝ) :
    HasDerivAt (parab x y z) (y + a • z) a := by
  have h := ((hasDerivAt_id' a).smul_const y).const_add x
  have h' := (((hasDerivAt_id' a).pow 2).div_const 2).smul_const z
  convert h.add h' using 1
  simp

theorem parab_initial (x y z : E) : HasDerivAt (parab x y z) y 0 := by
  simpa only [zero_smul,add_zero] using parab_rate x y z 0

def bendA (g : E → Form E) (x y : E) : E := - gamma g x y y

def bendB (g : E → Form E) (x v y w : E) : E :=
  -(fderiv ℝ (gamma g) x v y y + gamma g x w y + gamma g x y w)

def bendPos (g : E → Form E) (x y : E) := parab x y (bendA g x y)
def bendVel (g : E → Form E) (x v y w : E) := parab v w (bendB g x v y w)

def bendValue (g : E → Form E) (x v y w : E) (a : ℝ) : ℝ :=
  (1 + g (bendPos g x y a) (bendVel g x v y w a) (bendVel g x v y w a))/2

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
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E] {c Y : ℝ → E} {v w : E} {t : ℝ} {S : Set ℝ}

theorem bendA_rate (h : MetricAt g (c t)) (hc : HasDerivWithinAt c v S t)
    (hy : HasDerivWithinAt Y w S t) :
    HasDerivWithinAt (fun s => bendA g (c s) (Y s)) (bendB g (c t) v (Y t) w) S t := by
  have hg := (h.regular.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h₁ := ((hg.clm_apply hy).clm_apply hy).neg
  simp only [ContinuousLinearMap.add_apply] at h₁
  exact h₁

theorem bendPos_rate (h : MetricAt g (c t)) (hc : HasDerivWithinAt c v S t)
    (hy : HasDerivWithinAt Y w S t) (a : ℝ) :
    HasDerivWithinAt (fun s => bendPos g (c s) (Y s) a)
      (bendVel g (c t) v (Y t) w a) S t :=
  (hc.add (hy.const_smul a)).add ((bendA_rate h hc hy).const_smul (a^2/2))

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
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

theorem bend_accel (h : MetricAt g x) (v y w : E) :
    let A := bendA g x y
    let B := bendB g x v y w
    let U := fun a : ℝ => w + a • B +
      gamma g (bendPos g x y a) (y + a • A) (bendVel g x v y w a)
    HasDerivAt U (tensor g x y v y - gamma g x y (w + gamma g x y v)) 0 := by
  intro A B U
  have hreg : HasFDerivAt (gamma g) (fderiv ℝ (gamma g) x) x := (h.regular.differentiableAt le_rfl).hasFDerivAt
  have hh : HasDerivAt (parab x y A) y 0 := parab_initial x y A
  have hg : HasDerivAt (gamma g ∘ parab x y A) (fderiv ℝ (gamma g) x y) 0 := by
    have hreg' : HasFDerivAt (gamma g) (fderiv ℝ (gamma g) x) (parab x y A 0) := by
      rw [parab_zero]
      exact hreg
    exact HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (l:=gamma g) (f:=parab x y A)
      (F:=E) (E:=Symbols E) 0 hreg' hh
  have h₁ := ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add y
  have h₂ := ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add w
  have h₃ := h₂.add ((hg.clm_apply h₁).clm_apply (parab_initial v w B))
  simp only [ContinuousLinearMap.add_apply,one_smul,zero_smul,add_zero,
    Function.comp_apply,parab_zero] at h₃
  convert h₃ using 1
  unfold B A bendB bendA tensor
  rw [curvature_eq,h.Bsym y v y,h.symm v y,h.symm w y,h.symm v (gamma g x y y)]
  simp only [map_add,map_neg,ContinuousLinearMap.neg_apply]
  abel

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
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

def bendU (g : E → Form E) (x v y w : E) (a : ℝ) := w + a • bendB g x v y w +
  gamma g (bendPos g x y a) (y + a • bendA g x y) (bendVel g x v y w a)

theorem bend_first (v y w : E) {a : ℝ} (h : MetricAt g (bendPos g x y a)) :
    HasDerivAt (bendValue g x v y w)
      (g (bendPos g x y a) (bendU g x v y w a) (bendVel g x v y w a)) a := by
  have hc : HasDerivAt (bendPos g x y) (y + a • bendA g x y) a := parab_rate x y (bendA g x y) a
  have hv := parab_rate v w (bendB g x v y w) a
  have he := metric_along h hc.differentiableAt hv.differentiableAt hv.differentiableAt
  rw [covD_value hc hv,h.pos.symm (parab v w _ a)] at he
  convert (he.const_add 1).div_const 2 using 1
  unfold bendU bendVel
  ring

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
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

theorem bend_second (h : MetricAt g x) (v y w : E) :
    HasDerivAt (deriv (bendValue g x v y w))
      (g x (w + gamma g x v y) (w + gamma g x v y) - g x (tensor g x y v v) y) 0 := by
  have hc : HasDerivAt (bendPos g x y) y 0 := parab_initial _ _ _
  have hv : HasDerivAt (bendVel g x v y w) w 0 := parab_initial _ _ _
  have hu : HasDerivAt (bendU g x v y w)
      (tensor g x y v y - gamma g x y (w + gamma g x y v)) 0 := bend_accel h v y w
  have hx : bendPos g x y 0 = x := parab_zero _ _ _
  have hh : MetricAt g (bendPos g x y 0) := by rw [hx]; exact h
  have he := metric_along hh hc.differentiableAt hu.differentiableAt hv.differentiableAt
  have hz : bendU g x v y w 0 = w + gamma g x y v := by
    simp only [bendU,zero_smul,add_zero,hx,bendVel,parab_zero]
  rw [covD_value hc hu,covD_value hc hv,hx,hz,sub_add_cancel,
    show bendVel g x v y w 0 = v from parab_zero _ _ _,h.symm y v] at he
  have hk := h.tensor_skew y v y v
  rw [h.pos.symm y] at hk
  have hval : deriv (bendValue g x v y w) =ᶠ[𝓝 0] fun a =>
      g (bendPos g x y a) (bendU g x v y w a) (bendVel g x v y w a) := by
    filter_upwards [hc.continuousAt.eventually hh.eventually] with a ha
    exact (bend_first v y w ha).deriv
  convert he.congr_of_eventuallyEq hval using 1
  linarith only [hk]

end BoundaryArea.LC
end
end

/-! ## ChordBending -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 沿最短弦任意坐标片上的实际二次扰动，证明时间速度及能量密度二阶导数等于指标型。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

def components (p : M) (t : ℝ) (u : Coeff 7) : Space 8 :=
  alongChart I8 γ p (fun s => d.lift s u) t

def speed (p : M) (t : ℝ) := alongChart I8 γ p (d.vec 0) t

def raw (g : Space 8 → Form (Space 8)) (p : M) (t : ℝ) (u z : Coeff 7) :=
  d.components p t z - gamma g (extChartAt I8 p (γ t)) (d.speed p t) (d.components p t u)

def density (g : Space 8 → Form (Space 8)) (p : M) (t : ℝ) (u z : Coeff 7) :=
  bendValue g (extChartAt I8 p (γ t)) (d.speed p t) (d.components p t u) (d.raw g p t u z)

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

variable {γ : ℝ → M} {L t : ℝ}

local instance bendMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordJacobi
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

theorem density_second (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I8 p).source)
    (he : EqOn g (metricIn I8 p) (range I8)) (hg : MetricAt g (extChartAt I8 p (γ t)))
    (u z : Coeff 7) :
    HasDerivAt (deriv (d.density g p t u z)) (d.v.squareTerm t u z) 0 := by
  have hm : extChartAt I8 p (γ t) ∈ range I8 := mem_range_self _
  have hz := along_inner (X:=fun s => d.lift s z) (Y:=fun s => d.lift s z) hp
  have hr := radial_pair_chart hp (d.vec 0) (fun s => d.lift s u) (fun s => d.lift s u)
  rw [d.pairing ht,← he hm] at hz
  rw [d.radial_action ht,d.pairing ht,← he hm,curvature_extension he (I8).uniqueDiffOn hm hg] at hr
  have h := bend_second hg (d.speed p t) (d.components p t u) (d.raw g p t u z)
  unfold raw at h
  rw [sub_add_cancel] at h
  rw [Variation.squareTerm,d.curvature,hz,hr]
  exact h

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance chordRateTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

theorem speed_rate (hc : (height8.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I8 p).source) :
    HasDerivWithinAt (extChartAt I8 p ∘ γ) (d.speed p t) (Icc 0 L) t := by
  have hd := (segment_model hc d.length d.unit d.inside ht).derivative ht
  have hu := uniqueDiffOn_Icc d.length t ht
  have h := curve_change (mem_extChartAt_source (I:=I8) (γ t)) hp
    (d.unit.cont t ht) hd.hasDerivWithinAt
  have he : d.speed p t = derivWithin (extChartAt I8 p ∘ γ) (Icc 0 L) t := by
    unfold speed
    rw [show d.vec 0 = curveVelocity I8 γ (Icc 0 L) from funext d.tangent]
    exact velocity_components hp (d.unit.cont t ht) hu hd
  rw [he]
  exact h.differentiableWithinAt.hasDerivWithinAt

theorem raw_rate (hc : (height8.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I8 p).source)
    (he : EqOn g (metricIn I8 p) (range I8)) (hg : MetricAt g (extChartAt I8 p (γ t)))
    (X : Radial.Field 7) :
    HasDerivWithinAt (fun s => d.components p s (X.y s))
      (d.raw g p t (X.y t) (X.dy t)) (Icc 0 L) t := by
  have h := d.lift_deriv ht (X.diff t) p hp
  have hm : extChartAt I8 p (γ t) ∈ range I8 := mem_range_self _
  rw [(d.speed_rate hc ht hp).derivWithin (uniqueDiffOn_Icc d.length t ht),
    gamma_extension he (I8).uniqueDiffOn hm hg] at h
  exact h

theorem density_velocity (hc : (height8.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I8 p).source)
    (he : EqOn g (metricIn I8 p) (range I8)) (hg : MetricAt g (extChartAt I8 p (γ t)))
    (X : Radial.Field 7) (a : ℝ) :
    HasDerivWithinAt (fun s => bendPos g (extChartAt I8 p (γ s)) (d.components p s (X.y s)) a)
      (bendVel g (extChartAt I8 p (γ t)) (d.speed p t) (d.components p t (X.y t))
        (d.raw g p t (X.y t) (X.dy t)) a) (Icc 0 L) t :=
  bendPos_rate hg (d.speed_rate hc ht hp) (d.raw_rate hc ht hp he hg X) a

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## VariationDensity -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 把连续的六组系数送入能量函数，构造满足积分求导条件的密度。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

open Radial

theorem make_density {F : ℝ × E → ℝ} {Z : ℝ → E} {a b : ℝ}
    (hf : ContDiff ℝ 2 F) (hab : a ≤ b) (hz : ContinuousOn Z (Icc a b)) :
    ∃ d : Density, ∀ s ∈ Icc a b, ∀ r, d.value r s = F (r,Z s) := by
  let p := fun s => max a (min s b)
  let W := Z ∘ p
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hw : Continuous W := hz.comp_continuous hp
    (fun _ => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩)
  let u : ℝ × E := (1,0)
  let G := fun z => fderiv ℝ F z u
  let H := fun z => fderiv ℝ G z u
  have hg : ContDiff ℝ 1 G := (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hh : Continuous H := (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd (r s : ℝ) : HasDerivAt (fun q => (q,W s)) u r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r (W s))
  refine ⟨⟨fun r s => F (r,W s),fun r s => G (r,W s),fun r s => H (r,W s),
    fun r => hf.continuous.comp (continuous_const.prodMk hw),
    hg.continuous.comp (continuous_fst.prodMk (hw.comp continuous_snd)),
    hh.comp (continuous_fst.prodMk (hw.comp continuous_snd)),?_,?_⟩,?_⟩
  · exact fun r s => (hf.differentiable (by norm_num) (r,W s)).hasFDerivAt.comp_hasDerivAt r (hd r s)
  · exact fun r s => (hg.differentiable le_rfl (r,W s)).hasFDerivAt.comp_hasDerivAt (l:=G) r (hd r s)
  · intro s hs r
    change F (r,Z (p s)) = _
    rw [show p s = s by simp only [p,min_eq_left hs.2,max_eq_right hs.1]]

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → Form E} {x : E}

theorem smooth_patch (h : MetricAt g x) :
    ∃ G : E → Form E, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp (h.smooth.eventually (by simp))
  let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := fun s => x + χ s • (s-x)
  have hp : ContDiff ℝ 2 φ := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hm (s : E) : φ s ∈ ball x r := by
    by_cases hh : dist s x < r
    · rw [mem_ball,dist_eq_norm]
      simp only [φ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) (dist_eq_norm s x ▸ hh)
    · have hz : χ s = 0 := χ.zero_of_le_dist (le_of_not_gt hh)
      simpa only [φ,hz,zero_smul,add_zero] using (mem_ball_self (x:=x) hr)
  refine ⟨g ∘ φ,contDiff_iff_contDiffAt.mpr fun s => (hb _ (hm s)).comp s hp.contDiffAt,?_⟩
  filter_upwards [χ.eventuallyEq_one] with s hs
  change χ s = 1 at hs
  simp only [Function.comp_apply,φ,hs,one_smul,add_sub_cancel]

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
   {g : E → Form E} {x : E}

open Radial
abbrev BendData (E : Type*) := E × E × E × E × E × E

def bendData (g : E → Form E) (x v y w : E) : BendData E :=
  (x,y,bendA g x y,v,w,bendB g x v y w)

def actionValue (G : E → Form E) (p : ℝ × BendData E) : ℝ :=
  let X := parab p.2.1 p.2.2.1 p.2.2.2.1 p.1
  let V := parab p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 p.1
  (1 + G X V V)/2

theorem action_smooth (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (actionValue g) := by
  unfold actionValue parab
  fun_prop

theorem bendData_cont [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P]
    {c v y w : P → E} {s : P} {S : Set P} (hg : MetricAt g (c s))
    (hc : ContinuousWithinAt c S s) (hv : ContinuousWithinAt v S s)
    (hy : ContinuousWithinAt y S s) (hw : ContinuousWithinAt w S s) :
    ContinuousWithinAt (fun t => bendData g (c t) (v t) (y t) (w t)) S s := by
  have ha := hg.regular.continuousAt.comp_continuousWithinAt hc
  have hb := (hg.regular.fderiv_right (m:=0) (by norm_num)).continuousAt.comp_continuousWithinAt hc
  have hA := ((ha.clm_apply hy).clm_apply hy).neg
  have hB := (((((hb.clm_apply hv).clm_apply hy).clm_apply hy).add
    ((ha.clm_apply hw).clm_apply hy)).add ((ha.clm_apply hy).clm_apply hw)).neg
  exact hc.prodMk (hy.prodMk (hA.prodMk (hv.prodMk (hw.prodMk hB))))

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
   {g : E → Form E} {x : E}

open Radial

theorem density_deriv₂ (d : Density) (t : ℝ) {f : ℝ → ℝ} {z : ℝ}
    (he : (fun a => d.value a t) =ᶠ[𝓝 0] f)
    (hz : HasDerivAt (deriv f) z 0) : d.second 0 t = z := by
  have h : (fun a => d.first a t) =ᶠ[𝓝 0] deriv f := by
    filter_upwards [he.eventuallyEq_nhds] with a ha
    rw [← ha.deriv_eq,(d.d₁ a t).deriv]
  exact (d.d₂ 0 t).unique (hz.congr_of_eventuallyEq h)

end BoundaryArea.LC
end
end

/-! ## PatchAction -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 沿任一有度量延拓的坐标片构造扰动能量并两次积分求导。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

structure Patch (γ : ℝ → M) (a b : ℝ) where
  p : M
  g : Space 8 → Form (Space 8)
  G : Space 8 → Form (Space 8)
  eq : EqOn g (metricIn I8 p) (range I8)
  smooth : ContDiff ℝ 2 G
  point : ∀ s ∈ Icc a b, γ s ∈ (extChartAt I8 p).source ∧
    MetricAt g (extChartAt I8 p (γ s)) ∧ G =ᶠ[𝓝 (extChartAt I8 p (γ s))] g

variable [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

theorem local_patch (d : ChordJacobi γ L) (ht : t ∈ Icc 0 L) :
    ∃ U ∈ 𝓝 t, ∀ l r : ℝ, Icc l r ⊆ U ∩ Icc 0 L → Nonempty (Patch γ l r) := by
  obtain ⟨g,he,hg,_⟩ := metric_germ_six (γ t)
  obtain ⟨G,hG,hq⟩ := smooth_patch hg
  let p := γ t
  let c := extChartAt I8 p ∘ γ
  have hc : ContinuousWithinAt c (Icc 0 L) t :=
    (continuousAt_extChartAt (I:=I8) (γ t)).comp_continuousWithinAt
      (d.unit.cont t ht)
  have h : ∀ᶠ s in 𝓝[Icc 0 L] t, γ s ∈ (extChartAt I8 p).source ∧
      MetricAt g (c s) ∧ G =ᶠ[𝓝 (c s)] g :=
    by
      filter_upwards [(d.unit.cont t ht).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I:=I8) p),
        hc.eventually (hg.eventually.and hq.eventuallyEq_nhds)] with s hs hs'
      exact ⟨hs,hs'⟩
  obtain ⟨U,hU,hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  exact ⟨U,hU,fun _ _ hsub => ⟨⟨p,g,G,he,hG,fun _ hs => hU' (hsub hs)⟩⟩⟩

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance arcMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 7)

def coefficients (t : ℝ) : BendData (Space 8) :=
  bendData P.g (extChartAt I8 P.p (γ t)) (d.speed P.p t) (d.components P.p t (X.y t))
    (d.raw P.g P.p t (X.y t) (X.dy t))

theorem coefficients_cont (hc : (height8.boundaryForm M).lower 1) (ha : 0 ≤ a) (hb : b ≤ L) :
    ContinuousOn (d.coefficients P X) (Icc a b) := by
  intro s hs
  have ht := Icc_subset_Icc ha hb hs
  obtain ⟨hp,hg,_⟩ := P.point s hs
  have hv : ContinuousWithinAt (d.speed P.p) (Icc 0 L) s :=
    (d.parallel 0 s ht P.p hp).continuousWithinAt
  have hc' := (d.speed_rate hc ht hp).continuousWithinAt
  have hy := (d.raw_rate hc ht hp P.eq hg X).continuousWithinAt
  have hz : ContinuousWithinAt (fun t => d.components P.p t (X.dy t)) (Icc 0 L) s := by
    have he : (fun t => d.components P.p t (X.dy t)) =
        fun t => ∑ i : Fin 7, X.dy t i • alongChart I8 γ P.p (d.vec i.succ) t := by
      funext t
      simp only [components,alongChart,ChordFrame.lift,map_sum,map_smul]
    rw [he]
    apply tendsto_finset_sum
    intro i _
    exact
      ((continuous_apply i).comp X.cont).continuousWithinAt.smul
        (d.parallel i.succ s ht P.p hp).continuousWithinAt
  change MetricAt P.g ((extChartAt I8 P.p ∘ γ) s) at hg
  have hw := hz.sub (((hg.regular.continuousAt.comp_continuousWithinAt hc').clm_apply hv).clm_apply hy)
  exact (bendData_cont hg hc' hv hy hw).mono (Icc_subset_Icc ha hb)

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance pieceMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 7)

def cost (r : ℝ) : ℝ :=
  ∫ s in a..b, actionValue P.G (r,d.coefficients P X s)

theorem cost_density (hc : (height8.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∃ D : Density, d.cost P X = D.energy a b ∧
      (∀ t ∈ Icc a b, D.value 0 t = 1) ∧
      ∀ t ∈ Icc a b, D.second 0 t = d.v.term X X t := by
  obtain ⟨D,hD⟩ := make_density (action_smooth P.smooth) hab (d.coefficients_cont P X hc ha hb)
  have eq (t) (ht : t ∈ Icc a b) :
      (fun r => D.value r t) =ᶠ[𝓝 0] d.density P.g P.p t (X.y t) (X.dy t) := by
    let x := extChartAt I8 P.p (γ t)
    let y := d.components P.p t (X.y t)
    have hn : Tendsto (bendPos P.g x y) (𝓝 0) (𝓝 x) := by
      have h := (parab_initial x y (bendA P.g x y)).continuousAt.tendsto
      rw [parab_zero] at h
      exact h
    filter_upwards [hn.eventually (P.point t ht).2.2] with r hr
    rw [hD t ht r]
    change P.G (bendPos P.g x y r) = P.g (bendPos P.g x y r) at hr
    let v := bendVel P.g x (d.speed P.p t) y (d.raw P.g P.p t (X.y t) (X.dy t)) r
    exact congrArg (fun G : Form (Space 8) => (1 + G v v)/2) hr
  refine ⟨D,?_,?_,?_⟩
  · funext r
    exact intervalIntegral.integral_congr (fun t ht =>
      (hD t (by rwa [uIcc_of_le hab] at ht) r).symm)
  · intro t ht
    have h := Icc_subset_Icc ha hb ht
    have hm : extChartAt I8 P.p (γ t) ∈ range I8 := mem_range_self _
    have hh := along_inner (X:=d.vec 0) (Y:=d.vec 0) (P.point t ht).1
    rw [← P.eq hm] at hh
    have hu := orthonormal_iff_ite.mp (d.ortho t h) 0 0
    refine (eq t ht).self_of_nhds.trans ?_
    simp only [density,bendValue,bendPos,bendVel,parab_zero,speed,← hh,hu,if_true]
    norm_num
  · intro t ht
    exact density_deriv₂ D t (eq t ht)
      (d.density_second (Icc_subset_Icc ha hb ht) (P.point t ht).1 P.eq (P.point t ht).2.1 _ _)

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

def HasActionJet (F : ℝ → ℝ) (l q : ℝ) : Prop :=
  F 0 = l ∧ (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ F t) ∧ HasDerivAt (deriv F) q 0

theorem HasActionJet.add {F G : ℝ → ℝ} {l l' q q' : ℝ}
    (hf : HasActionJet F l q) (hg : HasActionJet G l' q') :
    HasActionJet (fun r => F r + G r) (l+l') (q+q') := by
  refine ⟨congrArg₂ (· + ·) hf.1 hg.1,?_,?_⟩
  · exact (hf.2.1.and hg.2.1).mono (fun _ h => h.1.add h.2)
  · apply (hf.2.2.fun_add hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.2.1,hg.2.1] with r hr hs
    exact deriv_fun_add hr hs

theorem jet_energy {a b : ℝ} (d : Density) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, d.value 0 t = 1) :
    HasActionJet (d.energy a b) (b-a) (∫ t in a..b, d.second 0 t) := by
  refine ⟨d.at_unit hab (fun t ht => h t (Ioo_subset_Icc_self ht)),
    Eventually.of_forall fun r => (d.diff hab r).differentiableAt,?_⟩
  rw [show deriv (d.energy a b) = _ from funext fun x => (d.diff hab x).deriv]
  exact diff_int hab (fun _ => d.c₁.comp (continuous_const.prodMk continuous_id)) d.c₂ d.d₂ 0

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance jetMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 7)

theorem cost_jet (hc : (height8.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    HasActionJet (d.cost P X) (b-a) (d.v.index a b X X) := by
  obtain ⟨D,hD,hu,he⟩ := d.cost_density P X hc ha hab hb
  have hj := jet_energy D hab hu
  rw [hD,← show (∫ t in a..b, D.second 0 t) = d.v.index a b X X from
    intervalIntegral.integral_congr (fun t ht => he t (by rwa [uIcc_of_le hab] at ht))]
  exact hj

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## ChordSecond -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 闭弦上有限段扰动能量和的二阶变分公式，包括折点处的极化恒等式。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

variable (d : ChordJacobi γ L) (X : Radial.Field 7)

/-- 有限段的能量和。分点不要求两侧由同一张坐标图给出。 -/
inductive Chain : ℝ → ℝ → (ℝ → ℝ) → Prop where
  | piece {l r} (ha : 0 ≤ l) (h : l ≤ r) (hb : r ≤ L) (P : Patch γ l r) :
      Chain l r (d.cost P X)
  | append {l s r F G} (ha : 0 ≤ l) (h₁ : l ≤ s) (h₂ : s ≤ r) (hb : r ≤ L)
      (f : Chain l s F) (g : Chain s r G) : Chain l r (fun x => F x + G x)

variable [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

theorem chain_exists (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∃ F, d.Chain X a b F := by
  let R := fun t => ∀ r ∈ Icc a t, ∃ F, d.Chain X a r F
  have hs := Icc_subset_Icc ha hb
  have h₀ := left_mem_Icc.mpr hab
  have hr : R a := by
    obtain ⟨U,hU,h⟩ := d.local_patch (hs h₀)
    obtain ⟨P⟩ := h a a (by simpa using And.intro (mem_of_mem_nhds hU) (hs h₀))
    intro r h'
    rw [le_antisymm h'.2 h'.1]
    exact ⟨_,Chain.piece ha le_rfl (hab.trans hb) P⟩
  have hg : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, R t ↔ R s := by
    intro t ht
    obtain ⟨U,hU,h⟩ := d.local_patch (hs ht)
    obtain ⟨r,hR,hb'⟩ := Metric.mem_nhds_iff.mp hU
    let V := ball t r ∩ Icc a b
    have hv : V.OrdConnected := ((convex_ball t r).inter (convex_Icc a b)).ordConnected
    have hstep : ∀ u ∈ V, ∀ v ∈ V, R u → R v := by
      intro u hu v hv' h' w hw
      rcases le_total w u with le|le
      · exact h' w ⟨hw.1,le⟩
      obtain ⟨F,hF⟩ := h' u ⟨hu.2.1,le_rfl⟩
      obtain ⟨P⟩ := h u w (by
        intro s hsw
        have hx := hv.out hu hv' (show s ∈ Icc u v from ⟨hsw.1,hsw.2.trans hw.2⟩)
        exact ⟨hb' hx.1,hs hx.2⟩)
      have hw' := hw.2.trans (hv'.2.2.trans hb)
      exact ⟨_,Chain.append ha hu.2.1 le hw' hF (Chain.piece (ha.trans hu.2.1) le hw' P)⟩
    have ht' : t ∈ V := ⟨mem_ball_self hR,ht⟩
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hR)] with s h'
    exact ⟨hstep t ht' s ⟨h'.2,h'.1⟩,hstep s ⟨h'.2,h'.1⟩ t ht'⟩
  exact (isPreconnected_Icc.induction₂ (fun u v => R u ↔ R v) hg
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    h₀ (right_mem_Icc.mpr hab)).mp hr b (right_mem_Icc.mpr hab)

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance chainMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 7)

theorem Chain.second (hc : (height8.boundaryForm M).lower 1)
    {F : ℝ → ℝ} (h : d.Chain X a b F) :
    HasActionJet F (b-a) (d.v.index a b X X) := by
  induction h with
  | piece ha h hb P => exact d.cost_jet P X hc ha h hb
  | @append l s r F G ha h₁ h₂ hb _ _ hf hg =>
    have e : d.v.index l s X X + d.v.index s r X X = d.v.index l r X X :=
      intervalIntegral.integral_add_adjacent_intervals
        (d.v.term_integrable ha h₁ (h₂.trans hb) X X)
        (d.v.term_integrable (ha.trans h₁) h₂ hb X X)
    have hh := hf.add hg
    rw [e,show s-l+(r-s) = r-l by ring] at hh
    exact hh

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

def leftTest (X Y : Radial.Field m) (q : ℝ) : Radial.Field m where
  y := fun s => X.y s + q • Y.y s
  dy := fun s => X.dy s + q • Y.dy s
  diff s := (X.diff s).add ((Y.diff s).const_smul q)
  cont := X.cont.add (Y.cont.const_smul q)

def rightTest (Y : Radial.Field m) (q : ℝ) : Radial.Field m where
  y := fun s => q • Y.y s
  dy := fun s => q • Y.dy s
  diff s := (Y.diff s).const_smul q
  cont := Y.cont.const_smul q

theorem broken_jet {F G : ℝ → ℝ} {s : ℝ} (v : Variation m L)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field m) (q : ℝ)
    (hf : HasActionJet F (s-0) (v.index 0 s (leftTest X Y q) (leftTest X Y q)))
    (hg : HasActionJet G (L-s) (v.index s L (rightTest Y q) (rightTest Y q))) :
    HasActionJet (fun r => F r + G r) L
      (v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y) := by
  have he : v.index 0 s (leftTest X Y q) (leftTest X Y q) +
      v.index s L (rightTest Y q) (rightTest Y q) =
      v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y :=
    v.expansion (d:=v.term (leftTest X Y q) (leftTest X Y q))
      (e:=v.term (rightTest Y q) (rightTest Y q)) hs X Y q (fun _ _ => rfl) (fun _ _ => rfl)
  have h := hf.add hg
  rw [he,show s-0+(L-s) = L by ring] at h
  exact h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance closedMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b s : ℝ}

theorem second_integral (hc : (height8.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (X : Radial.Field 7) :
    ∃ F, d.Chain X a b F ∧ HasActionJet F (b-a) (d.v.index a b X X) := by
  obtain ⟨F,h⟩ := d.chain_exists X ha hab hb
  exact ⟨F,h,Chain.second d X hc h⟩

theorem second_broken (hc : (height8.boundaryForm M).lower 1)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field 7) (q : ℝ) :
    ∃ F G, d.Chain (leftTest X Y q) 0 s F ∧ d.Chain (rightTest Y q) s L G ∧
      HasActionJet (fun r => F r + G r) L
        (d.v.index 0 s X X + 2*q*d.v.index 0 s X Y + q^2*d.v.index 0 L Y Y) := by
  obtain ⟨F,hF,hf⟩ := d.second_integral hc le_rfl hs.1.le hs.2.le (leftTest X Y q)
  obtain ⟨G,hG,hg⟩ := d.second_integral hc hs.1.le hs.2.le le_rfl (rightTest Y q)
  exact ⟨F,G,hF,hG,broken_jet d.v hs X Y q hf hg⟩

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## SeamComparison -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! Christoffel 变换律消去二阶坐标差。内点处两片端点相对中心图的距离都是 o(r²)。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

open Asymptotics

theorem seam_error {f f' : ℝ → E} (hf : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt f (f' r) r)
    (h₀ : f 0 = 0) (h₁ : f' 0 = 0) (h₂ : HasDerivAt f' 0 0) :
    f =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  obtain ⟨ε,hε,he⟩ := eventually_nhds_iff_ball.mp hf
  have h : f' =o[𝓝 (0:ℝ)] (fun r => (r-0)^1) := by
    simpa only [h₁,smul_zero,sub_zero,pow_one] using hasDerivAt_iff_isLittleO.mp h₂
  have hg := (convex_ball (0:ℝ) ε).isLittleO_pow_succ_real (mem_ball_self hε)
    (fun r hr => (he r hr).hasDerivWithinAt) (h.mono nhdsWithin_le_nhds)
  simpa only [nhdsWithin_eq_nhds.mpr (ball_mem_nhds (0:ℝ) hε),h₀,sub_zero] using hg

theorem parab_change {T : E → E} {y z v w : E}
    (h : ContDiffAt ℝ 2 T x) (hv : fderiv ℝ T x y = v)
    (hw : fderiv ℝ (fderiv ℝ T) x y y + fderiv ℝ T x z = w) :
    (fun r => T (parab x y z r) - parab (T x) v w r) =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let p := parab x y z
  have hp : p 0 = x := parab_zero _ _ _
  have hT : ContDiffAt ℝ 2 T (p 0) := by rw [hp]; exact h
  let D := fun r => fderiv ℝ T (p r) (y + r • z) - (v + r • w)
  apply seam_error (f':=D)
  · filter_upwards [(parab_initial x y z).continuousAt.eventually (hT.eventually (by simp))]
      with r hr
    exact (((hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (parab_rate x y z r)).fun_sub (parab_rate (T x) v w r))
  · rw [parab_zero,parab_zero,sub_self]
  · simp only [D,hp,zero_smul,add_zero,hv,sub_self]
  · have hd := ((hT.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have hh := hd.comp_hasDerivAt (f:=p) (0:ℝ) (parab_initial x y z)
    have hu := (hh.clm_apply (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add y)).fun_sub
      (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v)
    simp only [zero_smul,add_zero,one_smul,Function.comp_apply,hp,hw,sub_self] at hu
    exact hu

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
    [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}
open Asymptotics

def bendPoint (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] (p x : M) (u : E) :=
  let z := extChartAt I p x
  parab z u (-gammaOn (metricIn I p) (range I) z u u)

theorem coord_seam (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u : E) :
    (fun r => (extChartAt I q ∘ (extChartAt I p).symm) (bendPoint I p x u r) -
      bendPoint I q x (tangentCoordChange I p q x u) r) =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp (interior_chart hp hi)
  have ht : ContDiffAt ℝ 2 T z := ((change_smooth hp hq).contDiffAt hn).of_le (by norm_num)
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  let v := tangentCoordChange I p q x u
  have e : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hch := connection_change hp hq hi u u
  have h := parab_change (y:=u) (z:= -gamma (metricIn I p) z u u)
    (v:=v) (w:= -gamma (metricIn I q) (extChartAt I q x) v v) ht
    (by rw [hd]) (by
      have he : fderiv ℝ (fderiv ℝ T) z u u =
          tangentCoordChange I p q x (gamma (metricIn I p) z u u) -
          gamma (metricIn I q) (extChartAt I q x) v v := eq_sub_of_add_eq hch
      rw [he,hd,map_neg]
      abel)
  rw [e] at h
  simp only [bendPoint,gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hp hi)),gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hq hi))]
  exact h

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
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}
open Asymptotics

variable [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E] in
theorem bend_tendsto (p x : M) (u : E) :
    Tendsto (bendPoint I p x u) (𝓝 0) (𝓝 (extChartAt I p x)) := by
  let y := extChartAt I p x
  have h := (parab_initial y u (-gammaOn (metricIn I p) (range I) y u u)).continuousAt.tendsto
  rw [parab_zero] at h
  exact h

theorem metric_seam (hp : x ∈ (extChartAt I p).source) (hi : x ∈ I.interior M) (u : E) :
    (fun r => dist ((extChartAt I p).symm (bendPoint I p x u r))
      ((extChartAt I x).symm (bendPoint I x x (tangentCoordChange I p x x u) r)))
       =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let y := extChartAt I x x
  let A := (extChartAt I p).symm ∘ bendPoint I p x u
  let B := bendPoint I x x (tangentCoordChange I p x x u)
  have ha : Tendsto A (𝓝 0) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm' hp).tendsto.comp (bend_tendsto (I:=I) p x u)
    rwa [(extChartAt I p).left_inv hp] at h
  have hb : Tendsto B (𝓝 0) (𝓝 y) := bend_tendsto _ _ _
  have hc := (continuousAt_extChartAt (I:=I) x).tendsto.comp ha
  obtain ⟨r,hr,K,hK⟩ := chart_lipschitz I x
  have hm : ball y r ∩ range I ∈ 𝓝 y :=
    inter_mem (ball_mem_nhds _ hr) (mem_interior_iff_mem_nhds.mp hi)
  have he := coord_seam hp (mem_extChartAt_source x) hi u
  refine IsBigO.trans_isLittleO ?_ he
  apply isBigO_iff.mpr
  refine ⟨K,?_⟩
  filter_upwards [ha (extChartAt_source_mem_nhds (I:=I) x),hc hm,hb hm] with a h₁ h₂ h₃
  have h := hK.2.dist_le_mul (extChartAt I x (A a)) h₂ (B a) h₃
  rw [(extChartAt I x).left_inv (show A a ∈ (extChartAt I x).source from h₁),dist_eq_norm] at h
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact h

end BoundaryArea.LC
end
end

/-! ## InteriorIndex -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在开弦内以真实曲线比较距离，再消去任意小的二阶误差，得到带折点的指标型非负性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [IsRiemannianManifold I M] {a b : ℝ}

theorem patch_bound {z v : ℝ → E} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt z (v t) (Icc a b) t)
    (ht : MapsTo z (Icc a b) (extChartAt I p).target)
    (he : ∀ t ∈ Icc a b, f t = (1 + metricIn I p (z t) (v t) (v t))/2) :
    dist ((extChartAt I p).symm (z a)) ((extChartAt I p).symm (z b)) ≤ ∫ s in a..b, f s := by
  let φ := extChartAt I p
  let c := φ.symm ∘ z
  have hc : ContDiffOn ℝ 1 z (Icc a b) := fun t h =>
    within_one_of_rate (v:=v) h (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ⟨hd u hu,hv u hu⟩)
  have hm : ContMDiffOn 𝓘(ℝ) I 1 c (Icc a b) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.mpr hc) ht
  refine action_bound (I:=I) (γ:=c) hab hf ⟨hm,?_⟩
  intro t h
  have hn := Icc_mem_nhds h.1 h.2
  have hp : c t ∈ φ.source := φ.map_target (ht (Ioo_subset_Icc_self h))
  have hh : extChartAt I p ∘ c =ᶠ[𝓝 t] z := by
    filter_upwards [hn] with s hs
    exact φ.right_inv (ht hs)
  have hk := chart_velocity ((hm.contMDiffAt hn).mdifferentiableAt le_rfl) hp
  dsimp only at hk
  rw [hh.eq_of_nhds,hh.deriv_eq,((hd t (Ioo_subset_Icc_self h)).hasDerivAt hn).deriv] at hk
  rw [he t (Ioo_subset_Icc_self h),hk]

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
   {g : E → Form E} {x : E}

abbrev posJet (p : ℝ × BendData E) := parab p.2.1 p.2.2.1 p.2.2.2.1 p.1
abbrev velJet (p : ℝ × BendData E) := parab p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 p.1

theorem vel_cont : Continuous (velJet (E:=E)) := by unfold velJet parab; fun_prop

theorem jet_strip {S : Set E} {a b : ℝ} {Z : ℝ → BendData E}
    (hz : ContinuousOn Z (Icc a b)) (h : ∀ t ∈ Icc a b, S ∈ 𝓝 (Z t).1) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, posJet (r,Z t) ∈ S := by
  let f := fun p : ℝ × Icc a b => posJet (p.1,Z p.2)
  have h₀ : Continuous (posJet (E:=E)) := by unfold posJet parab; fun_prop
  have hc : Continuous f := h₀.comp (continuous_fst.prodMk
    ((continuousOn_iff_continuous_restrict.mp hz).comp continuous_snd))
  have hh : {(0:ℝ)} ×ˢ (univ : Set (Icc a b)) ⊆ f ⁻¹' interior S := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    change posJet (0,Z t) ∈ interior S
    unfold posJet
    rw [parab_zero]
    exact mem_interior_iff_mem_nhds.mpr (h _ t.2)
  obtain ⟨U,V,ho,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_interior.preimage hc) hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton _))] with r hr t ht
  exact interior_subset (he (show (r,(⟨t,ht⟩ : Icc a b)) ∈ U ×ˢ V from ⟨hr,hv trivial⟩))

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
   {g : E → Form E} {x : E}

open Asymptotics

variable {N : Type*} [MetricSpace N] {u v w x : ℝ → N} {F G : ℝ → ℝ}

def CostBound (u v : ℝ → N) (F : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), dist (u r) (v r) ≤ F r + ε * r^2

theorem CostBound.endpoints
    (h : ∀ᶠ r in 𝓝 (0:ℝ), dist (w r) (x r) ≤ F r)
    (hu : (fun r => dist (w r) (u r)) =o[𝓝 (0:ℝ)] fun r => r^2)
    (hv : (fun r => dist (x r) (v r)) =o[𝓝 (0:ℝ)] fun r => r^2) :
    CostBound u v F := by
  intro ε hε
  filter_upwards [h,hu.bound (half_pos hε),hv.bound (half_pos hε)] with r hr h₁ h₂
  simp only [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,abs_of_nonneg (sq_nonneg r)] at h₁ h₂
  rw [dist_comm] at h₁
  linarith only [h₁,h₂,hr,dist_triangle (u r) (w r) (v r),dist_triangle (w r) (x r) (v r)]

theorem CostBound.join (h : CostBound u v F) (k : CostBound v w G) :
    CostBound u w (fun r => F r + G r) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with r hr hr'
  linarith only [hr,hr',dist_triangle (u r) (v r) (w r)]

theorem CostBound.nonnegative {q l : ℝ}
    (h : CostBound u v F) (he : ∀ t, dist (u t) (v t) = l) (hj : HasActionJet F l q) :
    0 ≤ q := by
  by_contra! hq
  let ε := -q/4
  have hε : 0 < ε := by unfold ε; linarith
  let g := fun t : ℝ => ε * t^2
  have hg (t : ℝ) : HasDerivAt g (ε*(2*t)) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      (((hasDerivAt_id' t).pow 2).const_mul ε)
  have hk : HasActionJet g 0 (2*ε) := by
    refine ⟨by simp [g],Eventually.of_forall fun t => (hg t).differentiableAt,?_⟩
    rw [show deriv g = _ from funext fun t => (hg t).deriv]
    convert (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul ε) using 1
    ring
  have ht := hj.add hk
  have hl : IsLocalMin (fun r => F r + g r) 0 := by
    filter_upwards [h ε hε] with r hr
    change F 0 + g 0 ≤ _
    rw [hj.1,hk.1,add_zero,← he r]
    exact hr
  have hp := minimum_second hl ht.2.1 ht.2.2
  unfold ε at hp
  linarith

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

variable (d : ChordJacobi γ L) {p : M}
open Asymptotics

def trial (p : M) (t : ℝ) (u : Coeff 7) (r : ℝ) :=
  (extChartAt I8 p).symm (bendPoint I8 p (γ t) (d.components p t u) r)

def marker (t : ℝ) (u : Coeff 7) := d.trial (γ t) t u

theorem fixed (r : ℝ) : d.marker t 0 r = γ t := by
  have hz : d.components (γ t) t 0 = 0 := by simp [components,alongChart,ChordFrame.lift]
  simp only [marker,trial,hz,bendPoint,map_zero,neg_zero,
    parab,smul_zero,add_zero,(extChartAt I8 (γ t)).left_inv (mem_extChartAt_source _)]

theorem patch_trial (P : Patch γ a b) (ht : t ∈ Icc a b) (X : Radial.Field 7) (r : ℝ) :
    d.trial P.p t (X.y t) r = (extChartAt I8 P.p).symm (posJet (r,d.coefficients P X t)) := by
  have hm : extChartAt I8 P.p (γ t) ∈ range I8 := mem_range_self _
  unfold trial bendPoint
  rw [gamma_extension P.eq (I8).uniqueDiffOn hm (P.point t ht).2.1]
  rfl

variable [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M]
local instance seamRegTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem trial_error (hp : γ t ∈ (extChartAt I8 p).source) (ht : t ∈ Ioo 0 L) (u : Coeff 7) :
    (fun r => dist (d.trial p t u r) (d.marker t u r)) =o[𝓝 (0:ℝ)] fun r => r^2 := by
  have he : d.components (γ t) t u =
      tangentCoordChange I8 p (γ t) (γ t) (d.components p t u) :=
    chart_components hp (mem_extChartAt_source _) (fun s => d.lift s u)
  unfold marker trial
  rw [he]
  haveI : IsContinuousRiemannianBundle (Space 8) (fun x : M => TangentSpace I8 x) := by
    obtain ⟨g,hg,hi⟩ := (inferInstance : IsContMDiffRiemannianBundle I8 3 (Space 8)
      (fun y : M => TangentSpace I8 y)).exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  exact metric_seam hp (d.inside ht) _

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance boundMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 7)

theorem piece_distance (hc : (height8.boundaryForm M).lower 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    ∀ᶠ r in 𝓝 (0:ℝ), dist (d.trial P.p a (X.y a) r) (d.trial P.p b (X.y b) r) ≤
      d.cost P X r := by
  let Z := d.coefficients P X
  have hz : ContinuousOn Z (Icc a b) := d.coefficients_cont P X hc ha.le hb.le
  let S := (extChartAt I8 P.p).target ∩ {x | P.G x = metricIn I8 P.p x}
  have hu (t) (ht : t ∈ Icc a b) : S ∈ 𝓝 (Z t).1 := by
    obtain ⟨hp,_,he⟩ := P.point t ht
    have h₁ : range I8 ∈ 𝓝 (extChartAt I8 P.p (γ t)) :=
      mem_interior_iff_mem_nhds.mp
        (interior_chart hp (d.inside ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩))
    have h₂ := extChartAt_target_mem_nhdsWithin' hp
    rw [nhdsWithin_eq_nhds.mpr h₁] at h₂
    refine inter_mem h₂ ?_
    filter_upwards [he,h₁] with y hy hy'
    exact hy.trans (P.eq hy')
  obtain ⟨D,hD⟩ := make_density (action_smooth P.smooth) hab hz
  filter_upwards [jet_strip hz hu] with r hr
  let z := fun t => posJet (r,Z t)
  let v := fun t => velJet (r,Z t)
  have hv : ContinuousOn v (Icc a b) := vel_cont.comp_continuousOn (continuousOn_const.prodMk hz)
  have he : d.cost P X r = ∫ s in a..b, D.value r s :=
    intervalIntegral.integral_congr (fun t ht => (hD t (by rwa [uIcc_of_le hab] at ht) r).symm)
  rw [he,d.patch_trial P (left_mem_Icc.mpr hab),d.patch_trial P (right_mem_Icc.mpr hab)]
  refine patch_bound (I:=I8) (p:=P.p) (z:=z) hab (D.c₀ r) hv ?_
    (fun t ht => (hr t ht).1) ?_
  · intro t ht
    obtain ⟨hp,hg,_⟩ := P.point t ht
    have hs := Icc_subset_Icc ha.le hb.le
    exact (d.density_velocity hc (hs ht) hp P.eq hg X r).mono hs
  · intro t ht
    rw [hD t ht r]
    exact congrArg (fun G : Form (Space 8) => (1 + G (v t) (v t))/2) (hr t ht).2

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance middleMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b s : ℝ}

theorem Chain.compare (hc : (height8.boundaryForm M).lower 1)
    {X : Radial.Field 7} {F : ℝ → ℝ} (h : d.Chain X a b F) (ha : 0 < a) (hb : b < L) :
    CostBound (d.marker a (X.y a)) (d.marker b (X.y b)) F := by
  induction h with
  | piece _ hab _ P =>
    exact CostBound.endpoints (d.piece_distance P X hc ha hab hb)
      (d.trial_error (P.point _ (left_mem_Icc.mpr hab)).1 ⟨ha,hab.trans_lt hb⟩ _)
      (d.trial_error (P.point _ (right_mem_Icc.mpr hab)).1 ⟨ha.trans_le hab,hb⟩ _)
  | append _ h₁ h₂ _ _ _ hf hg =>
    exact (hf ha (h₂.trans_lt hb)).join (hg (ha.trans_le h₁) hb)

theorem interior_index (hc : (height8.boundaryForm M).lower 1)
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (hb : b < L) (X Y : Radial.Field 7)
    (hx : X.y a = 0) (hy : Y.y b = 0) (hs : X.y s = Y.y s) :
    0 ≤ d.v.index a s X X + d.v.index s b Y Y := by
  obtain ⟨F,hF,hf⟩ := d.second_integral hc ha.le has (hsb.trans hb.le) X
  obtain ⟨G,hG,hg⟩ := d.second_integral hc (ha.le.trans has) hsb hb.le Y
  have h₁ := Chain.compare d hc hF ha (hsb.trans_lt hb)
  have h₂ := Chain.compare d hc hG (ha.trans_le has) hb
  rw [hs,hx] at h₁
  rw [hy] at h₂
  apply (h₁.join h₂).nonnegative _ (hf.add hg)
  intro r
  rw [d.fixed,d.fixed,d.unit _ ⟨ha.le,has.trans (hsb.trans hb.le)⟩ _
    ⟨(ha.le.trans has).trans hsb,hb.le⟩]
  rw [abs_of_nonpos (sub_nonpos.mpr (has.trans hsb))]
  ring

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## ClosedIndex -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从内部闭区间逼近整条最短弦，保持折点场值不变。证明指标型非负和开弦无共轭点。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

def tiltField (X : Radial.Field m) (s : ℝ) (u : Coeff m) : Radial.Field m where
  y := fun t => X.y t - (t-s) • u
  dy := fun t => X.dy t - u
  diff t := by
    simpa only [one_smul] using (X.diff t).fun_sub (((hasDerivAt_id' t).sub_const s).smul_const u)
  cont := X.cont.sub continuous_const

def adjust (X : Radial.Field m) (s a : ℝ) := tiltField X s ((a-s)⁻¹ • X.y a)

theorem adjust_at (X : Radial.Field m) {s a : ℝ} (ha : a ≠ s) :
    (adjust X s a).y a = 0 := by
  simp only [adjust,tiltField,smul_inv_smul₀ (sub_ne_zero.mpr ha),sub_self]

theorem adjust_center (X : Radial.Field m) (s a : ℝ) : (adjust X s a).y s = X.y s := by
  simp [adjust,tiltField]

theorem adjust_eq (X : Radial.Field m) {a : ℝ} (s : ℝ) (ha : X.y a = 0) :
    adjust X s a = X := by
  simp [adjust,tiltField,ha]

def tiltFieldTerm (v : Variation m L) (X : Radial.Field m) (s : ℝ) (u : Coeff m) (t : ℝ) :=
  let Y := tiltField X s u
  v.squareTerm (max 0 (min t L)) (Y.y t) (Y.dy t)

theorem tiltField_continuous (v : Variation m L) (hl : 0 ≤ L) (X : Radial.Field m) (s : ℝ) :
    Continuous (Function.uncurry (tiltFieldTerm v X s)) := by
  let y := fun p : Coeff m × ℝ => X.y p.2 - (p.2-s) • p.1
  let z := fun p : Coeff m × ℝ => X.dy p.2 - p.1
  let c := fun p : Coeff m × ℝ => max 0 (min p.2 L)
  have hc : Continuous c := by unfold c; fun_prop
  have hx : Continuous X.y := continuous_iff_continuousAt.mpr fun t => (X.diff t).continuousAt
  have hy : Continuous y := (hx.comp continuous_snd).sub
    ((continuous_snd.sub continuous_const).smul continuous_fst)
  have hz : Continuous z := (X.cont.comp continuous_snd).sub continuous_fst
  have hk (i j) : Continuous (fun p => v.K (c p) i j) :=
    (v.cK i j).comp_continuous hc (fun _ => ⟨le_max_left _ _,max_le hl (min_le_right _ _)⟩)
  have hw : Continuous (fun p => v.K (c p) *ᵥ y p) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ fun j _ => (hk i j).mul ((continuous_apply j).comp hy)
  change Continuous (fun p => z p ⬝ᵥ z p - (v.K (c p) *ᵥ y p) ⬝ᵥ y p)
  simp only [dotProduct]
  fun_prop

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem adjust_cont (v : Variation m L) (X : Radial.Field m) {s a : ℝ}
    (hs : s ∈ Icc 0 L) (ha : a ∈ Icc 0 L) (he : a ≠ s) :
    ContinuousWithinAt (fun r => v.index s r (adjust X s r) (adjust X s r)) (Icc 0 L) a := by
  let U := fun r => (r-s)⁻¹ • X.y r
  have hu : ContinuousAt U a :=
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr he)).smul (X.diff a).continuousAt
  have hf := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=s) (μ:=volume) (tiltField_continuous v (hs.1.trans hs.2) X s)
  have hh := hf.continuousAt.comp (hu.prodMk_nhds continuousAt_id)
  apply hh.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply intervalIntegral.integral_congr
    intro t ht
    have h := uIcc_subset_Icc hs hr ht
    simp only [tiltFieldTerm,min_eq_left h.2,max_eq_right h.1]
    rfl
  · apply intervalIntegral.integral_congr
    intro t ht
    have h := uIcc_subset_Icc hs ha ht
    simp only [tiltFieldTerm,min_eq_left h.2,max_eq_right h.1]
    rfl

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem endpoint_index (v : Variation m L) {s : ℝ} (hs : s ∈ Ioo 0 L)
    (X Y : Radial.Field m) (hx : X.y 0 = 0) (hy : Y.y L = 0) (hc : X.y s = Y.y s)
    (h : ∀ a b, 0 < a → a ≤ s → s ≤ b → b < L → ∀ U W : Radial.Field m,
      U.y a = 0 → W.y b = 0 → U.y s = W.y s → 0 ≤ v.index a s U U + v.index s b W W) :
    0 ≤ v.index 0 s X X + v.index s L Y Y := by
  have hl := hs.1.trans hs.2
  let S := Icc 0 L
  have h₁ := adjust_cont v X (Ioo_subset_Icc_self hs) (left_mem_Icc.mpr hl.le) hs.1.ne
  have h₂ := adjust_cont v Y (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hl.le) hs.2.ne'
  have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[S] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,Icc_mem_nhdsGT hl⟩
  have hw : Tendsto (fun r : ℝ => L-r) (𝓝[>] 0) (𝓝[S] L) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x:=L)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT hl] with t ht
      exact ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  have hh := (h₁.tendsto.comp hu).neg.add (h₂.tendsto.comp hw)
  simp only [Function.comp_apply,adjust_eq X s hx,adjust_eq Y s hy] at hh
  have hr (a) (U : Radial.Field m) : -v.index s a U U = v.index a s U U :=
    (intervalIntegral.integral_symm s a).symm
  rw [← hr]
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))] with r h'
  have h₃ := (lt_min_iff.mp h'.2).1
  have h₄ : s < L - r := by linarith [(lt_min_iff.mp h'.2).2]
  simp only [hr]
  apply h _ _ h'.1 h₃.le h₄.le (sub_lt_self _ h'.1)
  · exact adjust_at X h₃.ne
  · exact adjust_at Y h₄.ne'
  · rw [adjust_center,adjust_center,hc]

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

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

/-- 数值谓词 SecondAtMinimum 等价于非负性。这里的见证只是二次函数。
几何上的指标型不等式需另证。 -/
theorem minimum_iff_nonneg {q : ℝ} : SecondAtMinimum q ↔ 0 ≤ q := by
  refine ⟨SecondAtMinimum.nonneg,fun h => ?_⟩
  let f := fun x : ℝ => q * x^2 / 2
  have hf (x) : HasDerivAt f (q*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul q).div_const 2 using 1
    ring
  refine ⟨f,?_,Eventually.of_forall fun x => (hf x).differentiableAt,?_⟩
  · apply Eventually.of_forall
    intro x
    change f 0 ≤ f x
    simp only [f,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div]
    positivity
  · rw [show deriv f = _ from funext fun x => (hf x).deriv]
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul q

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance indexMetricTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 8 → Form (Space 8)}

variable {a b s : ℝ}

theorem index_nonnegative (hc : (height8.boundaryForm M).lower 1)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field 7)
    (hx : X.y 0 = 0) (hy : Y.y L = 0) (he : X.y s = Y.y s) :
    0 ≤ d.v.index 0 s X X + d.v.index s L Y Y :=
  endpoint_index d.v hs X Y hx hy he
    (fun _ _ ha has hsb hb => d.interior_index hc ha has hsb hb)

theorem second (hc : (height8.boundaryForm M).lower 1) : d.v.SecondVariation := by
  intro s hs X Y hx hx' hy hy' q
  apply minimum_iff_nonneg.mpr
  have he : d.v.index 0 s (leftTest X Y q) (leftTest X Y q) +
      d.v.index s L (rightTest Y q) (rightTest Y q) =
      d.v.index 0 s X X + 2*q*d.v.index 0 s X Y + q^2*d.v.index 0 L Y Y :=
    d.v.expansion (d:=d.v.term (leftTest X Y q) (leftTest X Y q))
      (e:=d.v.term (rightTest Y q) (rightTest Y q)) hs X Y q (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← he]
  exact d.index_nonnegative hc hs _ _ (by simp [leftTest,hx,hy]) (by simp [rightTest,hy'])
    (by simp [leftTest,rightTest,hx'])

theorem no_conjugate (hc : (height8.boundaryForm M).lower 1) (ht : t ∈ Ioo 0 L) :
    (d.v.J t).det ≠ 0 := d.v.no_conjugate (d.second hc) ht

end ChordJacobi
end BoundaryArea.Eight
end
end
