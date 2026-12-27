import BoundaryArea.SegmentTransport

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
    have h₇ : DifferentiableAt ℝ (extChartAt I (γ s) ∘ γ) s :=
      (h₅.differentiableAt (by norm_num)).congr_of_eventuallyEq h₆
    have h₈ := metric_along (c:=extChartAt I (γ s) ∘ γ) (interiorMetric I (p:=γ s) (hi hs)) h₇ h₁ h₃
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
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance parallelTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))

include hc hl hu hi in
theorem segment_velocity :
    (∀ s ∈ Icc 0 L, ParallelAt I4 γ (Icc 0 L) (curveVelocity I4 γ (Icc 0 L)) s) ∧
    (∀ s ∈ Icc 0 L, ‖curveVelocity I4 γ (Icc 0 L) s‖ = 1) ∧
    (∀ s ∈ Ioo 0 L, curveVelocity I4 γ (Icc 0 L) s = mfderiv 𝓘(ℝ) I4 γ s 1) := by
  let V := curveVelocity I4 γ (Icc 0 L)
  have hmodel := fun s hs => segment_model hc hl hu hi (t:=s) hs
  have hp := velocity_trace hl hu.cont hmodel hi (fun s hs => (segment_geodesic hu hs hi).1)
  have hvel (s) (hs : s ∈ Ioo 0 L) : V s = mfderiv 𝓘(ℝ) I4 γ s 1 :=
    velocity_eq (V:=fun u => mfderiv 𝓘(ℝ) I4 γ u 1)
      ((segment_geodesic hu hs hi).1 _ (mem_extChartAt_source (γ s))).1 (Icc_mem_nhds hs.1 hs.2)
  refine ⟨?_,?_,hvel⟩
  · obtain ⟨Y,hy,hy'⟩ := transport_segment hc hl hu hi (V 0)
    have he (s) (hs : s ∈ Icc 0 L) : V s = Y s :=
      trace_unique hmodel hu.cont hi hp (trace_of_parallel hy') hy.symm hs
    intro s hs q hq
    have h : EqOn (alongChart I4 γ q V) (alongChart I4 γ q Y) (Icc 0 L) :=
      fun a ha => congrArg _ (he a ha)
    rw [show alongChart I4 γ q (curveVelocity I4 γ (Icc 0 L)) s = _ from h hs]
    exact (hy' s hs q hq).congr (fun a ha => h ha) (h hs)
  · intro s hs
    have ha : L/2 ∈ Ioo 0 L := ⟨half_pos hl,half_lt_self hl⟩
    have hh := (trace_pairing hmodel hu.cont hi hp hp hs).trans
      (trace_pairing hmodel hu.cont hi hp hp (Ioo_subset_Icc_self ha)).symm
    unfold V at hvel
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hvel _ ha,
      (segment_geodesic hu ha hi).2.2.1] at hh
    exact (sq_eq_one_iff.mp hh).resolve_right (by linarith [norm_nonneg (curveVelocity I4 γ (Icc 0 L) s)])
end BoundaryArea.Four
end
