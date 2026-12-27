import BoundaryArea.CoordinateExit

/-! 最短方向的稳定性、坐标无关的非奇异性和正则像补集的二择一。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable {F : Flow (Space 4) (p:M)}

omit [IsManifold I4 3 M] [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem Hits.nearby_directions {u : Dir} {x : (I4).boundary M}
    (hx : Hits F u x) (hs : ∀ v, Hits F v x → v = u)
    {W : Set Dir} (hw : W ∈ 𝓝 u) :
    ∀ᶠ y in 𝓝 x, ∀ v, Hits F v y → v ∈ W := by
  let S := Dir × (I4).boundary M
  let l := fun z : S => dist (p:M) (z.2:M)
  let B := fun z : S => l z • (z.1:Space 4)
  have hy : Continuous (fun z : S => (z.2:M)) := continuous_subtype_val.comp continuous_snd
  have hl : Continuous l := continuous_const.dist hy
  have hb : Continuous B := hl.smul (continuous_subtype_val.comp continuous_fst)
  let T := B ⁻¹' F.D
  have ht : ContinuousOn (fun z : S => F.F (B z)) T :=
    (F.cont.mono inter_subset_left).comp hb.continuousOn (mapsTo_preimage _ _)
  let U := T ∩ (fun z : S => dist (F.F (B z)) (z.2:M)) ⁻¹' {0}
  have hu : IsClosed U := (continuous_dist.comp_continuousOn (ht.prodMk hy.continuousOn))
    |>.preimage_isClosed_of_isClosed (F.closed_D.preimage hb) isClosed_singleton

  let A : Set S := Prod.fst ⁻¹' (interior W)ᶜ ∩ U
  have ha : IsClosed A := (isOpen_interior.isClosed_compl.preimage continuous_fst).inter hu
  have hc : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace _ ha
  have hn : x ∉ Prod.snd '' A := by
    rintro ⟨⟨v,y⟩,⟨hv,hv',he⟩,hy'⟩
    change y = x at hy'
    subst y
    have hm : Hits F v x := ⟨hx.1,hv',dist_eq_zero.mp he⟩
    exact hv (show v ∈ interior W from (hs _ hm).symm ▸ mem_interior_iff_mem_nhds.mpr hw)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy'
  intro v hv
  by_contra hv'
  exact hy' ⟨(v,y),⟨fun h => hv' (interior_subset h),hv.2.1,dist_eq_zero.mpr hv.2.2⟩,rfl⟩

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

theorem hit_of_ne {u : Dir} (h : endpoint hc c p u ≠ p) :
    Hits (polarAt hc c p).toFlow u (endpoint hc c p u) := by
  unfold endpoint exitPoint at *
  split
  · rename_i hs
    exact hs.choose_spec
  · rename_i hs
    rw [dif_neg hs] at h
    exact (h rfl).elim

/-- 唯一命中和局部单射延拓迫使附近方向全部命中。 -/
theorem realized {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I4).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {W : Set Dir} (hw : W ∈ 𝓝 u) (hi : InjOn G W) :
    ∀ᶠ v in 𝓝 u, v ∈ hitSet hc c p ∧ G v = endpoint hc c p v ∧
      ∀ w, Hits (polarAt hc c p).toFlow w (endpoint hc c p v) → w = v := by
  have hx : Hits (polarAt hc c p).toFlow u (endpoint hc c p u) := hu
  have hm : G u = endpoint hc c p u := by
    have hv := mem_of_mem_nhdsWithin hu (show {v | G v = endpoint hc c p v} ∈ 𝓝[hitSet hc c p] u from ha)
    exact hv
  have ht : Tendsto G (𝓝 u) (𝓝 (endpoint hc c p u)) := by rw [← hm]; exact hG.tendsto
  have hn : endpoint hc c p u ≠ p := by
    intro h
    have h₀ := hx.1
    rw [h,dist_self] at h₀
    exact lt_irrefl _ h₀
  let A := {v | v ∈ hitSet hc c p → G v = endpoint hc c p v}
  have hA : A ∈ 𝓝 u := eventually_nhdsWithin_iff.mp ha
  have hd := hx.nearby_directions hs (inter_mem hw hA)
  filter_upwards [hw,ht.eventually hd,ht.eventually (eventually_ne_nhds hn)] with v hv h₁ h₂
  have hh (w : Dir) (h : Hits (polarAt hc c p).toFlow w (G v)) : w = v := by
    obtain ⟨h₃,h₄⟩ := h₁ w h
    have he : endpoint hc c p w = G v := exit_eq hc h
    have h₅ : w ∈ hitSet hc c p := by
      change Hits _ w (endpoint hc c p w)
      rwa [he]
    exact hi h₃ hv ((h₄ h₅).trans he)
  obtain ⟨w,_,hw'⟩ := arrival_exists hc c p (G v) h₂
  change endpoint hc c p w = G v at hw'
  have hw₀ := hit_of_ne hc c p (u:=w) (hw'.symm ▸ h₂)
  rw [hw'] at hw₀
  have he : w = v := hh w hw₀
  subst w
  exact ⟨hit_of_ne hc c p (hw'.symm ▸ h₂),hw'.symm,by rw [hw']; exact hh⟩

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem Charts.distance_lower (d : Charts E F x a) (hc : ContinuousAt F x) :
    ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ K * dist (F u) (F v) := by
  obtain ⟨G,he,hg⟩ := d.normalized
  obtain ⟨U,hu,h₁,h₂⟩ := coordinate_bound (G:=G) (L:=(d.L : E →L[ℝ] E))
    (K:=2) (by norm_num) d.hp d.hq hc he hg
  let T := d.L.symm.toContinuousLinearMap
  refine ⟨4*(‖T‖+1),by positivity,U,hu,?_⟩
  intro u hu v hv
  have hl := T.le_opNorm (d.L (d.P u) - d.L (d.P v))
  rw [map_sub] at hl
  have ht (z : E) : T (d.L z) = z := d.L.symm_apply_apply _
  rw [ht,ht,← dist_eq_norm,← dist_eq_norm] at hl
  have ha := (h₁ u hu v hv).2
  have hb := (h₂ u hu v hv).2
  simp only [id_eq,comp_apply,NNReal.coe_ofNat] at ha hb
  change dist (d.L (d.P u)) (d.L (d.P v)) ≤ 2 * dist (F u) (F v) at hb
  linarith only [ha,hl,mul_le_mul_of_nonneg_left hb (norm_nonneg T),dist_nonneg (x:=F u) (y:=F v)]

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem det_of_lower [FiniteDimensional ℝ E] {g : E → E} {z : E} {L : E →L[ℝ] E}
    (h : HasStrictFDerivAt g L z) {K : ℝ} (hk : 0 < K)
    (hl : ∀ᶠ y in 𝓝 z, dist y z ≤ K * dist (g y) (g z)) : L.det ≠ 0 := by
  let c : ℝ≥0 := ⟨(2*K)⁻¹,by positivity⟩
  obtain ⟨U,hu,hU⟩ := h.approximates_deriv_on_nhds (c:=c) (Or.inr (show 0 < c by
    change 0 < (2*K)⁻¹; positivity))
  have hz : ∀ v : E, L v = 0 → v = 0 := by
    intro v hv
    have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ => z+t • v) := by fun_prop
      simpa using hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨t,hm,ht₁,ht₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (ht.eventually (inter_mem hu hl : _ ∈ 𝓝 z))).exists
    have hh := hU _ ht₁ z (mem_of_mem_nhds hu)
    rw [add_sub_cancel_left,map_smul,hv,smul_zero,sub_zero,← dist_eq_norm] at hh
    change dist (g (z+t • v)) (g z) ≤ (2*K)⁻¹ * ‖t • v‖ at hh
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
    have h₁ : dist (z+t • v) z ≤ K * dist (g (z+t • v)) (g z) := ht₂
    rw [dist_eq_norm,add_sub_cancel_left] at h₁
    have hzero : ‖t • v‖ = 0 := by linarith only [hh,h₁,norm_nonneg (t • v)]
    exact (smul_eq_zero.mp (norm_eq_zero.mp hzero)).resolve_left (ne_of_gt (show 0 < t from hm))
  have hi : Injective L.toLinearMap := fun a b he =>
    sub_eq_zero.mp (hz (a-b) (by rw [map_sub]; exact sub_eq_zero.mpr he))
  have hu' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact isUnit_iff_ne_zero.mp (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hu'⟩).isUnit_det'

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem coord_nonsingular [FiniteDimensional ℝ E]
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    (hc : ContinuousAt F x)
    (hd : ContDiffAt ℝ 1 (Q ∘ F ∘ P.symm) (P x))
    {K : ℝ} (hk : 0 < K) (hl : ∀ᶠ y in 𝓝 x, dist y x ≤ K * dist (F y) (F x)) :
    (fderiv ℝ (Q ∘ F ∘ P.symm) (P x)).det ≠ 0 := by
  apply det_of_lower (hd.hasStrictFDerivAt le_rfl) (K:=2*(K*2)) (by positivity)
  obtain ⟨U,hu,hU⟩ := hp.2 2 (by norm_num)
  obtain ⟨V,hv,hV⟩ := hq.2 2 (by norm_num)
  have ht : Tendsto P.symm (𝓝 (P x)) (𝓝 x) := by
    have ht₁ := (P.continuousAt_symm (P.map_source hm)).tendsto
    rwa [P.left_inv hm] at ht₁
  filter_upwards [P.open_target.mem_nhds (P.map_source hm),ht.eventually hl,
    ht.eventually (eventually_mem_set.mpr hu),
    ht.eventually (hc.eventually (eventually_mem_set.mpr hv))] with y hy h₁ h₂ h₃
  have ha := (hU (P.symm y) h₂ x (mem_of_mem_nhds hu)).1
  have hb := (hV (F (P.symm y)) h₃ (F x) (mem_of_mem_nhds hv)).2
  rw [P.right_inv hy] at ha
  simp only [id_eq,NNReal.coe_ofNat] at ha hb
  simp only [comp_apply,P.left_inv hm,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hb hk.le)) (by norm_num))

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem branch_chart {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hn : F x ∈ Q.source)
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    {ψ : E → E} {A : E ≃L[ℝ] E} (hd : HasStrictFDerivAt ψ (A : E →L[ℝ] E) (P x))
    (hx : ψ (P x) = Q (F x)) (ha : ∀ᶠ u in 𝓝[R] x, F u ∈ Q.source ∧ ψ (P u) = Q (F u)) :
    ∃ G : X → Y, ContinuousAt G x ∧ G =ᶠ[𝓝[R] x] F ∧
      Nonempty (Charts E G x |(A : E →L[ℝ] E).det|) := by
  let G := Q.symm ∘ ψ ∘ P
  have h₀ : G x = F x := by simp only [G,comp_apply,hx,Q.left_inv hn]
  have ht : ψ (P x) ∈ Q.target := hx.symm ▸ Q.map_source hn
  refine ⟨G,((Q.continuousAt_symm ht).comp hd.continuousAt).comp hp.1,?_,?_⟩
  · filter_upwards [ha] with v hv
    simp only [G,comp_apply,hv.2,Q.left_inv hv.1]
  refine ⟨⟨P,Q,A,hm,by rwa [h₀],hp,by rwa [h₀],?_,rfl⟩⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [P.open_target.mem_nhds (P.map_source hm),
    hd.continuousAt.preimage_mem_nhds (Q.open_target.mem_nhds ht)] with v hv hv'
  simp only [comp_apply,G,P.right_inv hv,Q.right_inv (show ψ v ∈ Q.target from hv')]

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

/-- 命中集上的局部可逆延拓足以使唯一命中方向处于正则集内部。 -/
theorem regular_of_chart {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I4).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {a : ℝ} (d : MetricVolume.Charts (Space 3) G u a) :
    u ∈ e.regularSet hc c p := by
  obtain ⟨K,hk,U,hm,hU⟩ := d.distance_lower hG
  have hi : InjOn G U := by
    intro v hv w hw he
    have h := hU v hv w hw
    rw [he,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have hh := realized hc c p hu hs hG ha hm hi
  obtain ⟨V,hV,hv,ho⟩ := _root_.mem_nhds_iff.mp (inter_mem hm hh)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv.mem_nhds ho] with v h
  have hh' := hV h
  have hn := hv.mem_nhds h
  have hh₁ : hitSet hc c p ∈ 𝓝 v := mem_of_superset hn fun _ h' => (hV h').2.1
  have hc' : ContinuousAt (endpoint hc c p) v :=
    ((polarAt_full hc c p).hit_continuous hc (R:=hitSet hc c p) (X:=endpoint hc c p)
      (fun _ h' => h')).continuousAt hh₁
  have hp := e.expr_smooth hc c p (mem_interior_iff_mem_nhds.mpr hh₁)
  refine ⟨hh'.2.1,hh'.2.2.2,?_⟩
  refine MetricVolume.coord_nonsingular (P:=e.src v) (Q:=e.dst (endpoint hc c p v))
    (e.src_mem v) (e.source_orth v) (e.target_orth _) hc' hp hk ?_
  filter_upwards [hn] with w hw
  rw [← (hV hw).2.2.1,← hh'.2.2.1]
  exact hU w (hV hw).1 v hh'.1

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

theorem regular_of_extension {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {ψ : Space 3 → Space 3} (hd : ContDiffAt ℝ 1 ψ (e.src u u))
    (hn : (fderiv ℝ ψ (e.src u u)).det ≠ 0)
    (ha : ∀ᶠ v in 𝓝[hitSet hc c p] u,
      ψ (e.src u v) = e.dst (endpoint hc c p u) (endpoint hc c p v)) :
    u ∈ e.regularSet hc c p := by
  let Q := e.dst (endpoint hc c p u)
  let L := fderiv ℝ ψ (e.src u u)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt ψ (A : Space 3 →L[ℝ] Space 3) (e.src u u) :=
    hd.hasStrictFDerivAt le_rfl
  have hv := mem_of_mem_nhdsWithin hu ha
  have h₀ : ψ (e.src u u) = Q (endpoint hc c p u) := hv
  have hc' : ContinuousWithinAt (endpoint hc c p) (hitSet hc c p) u :=
    (polarAt_full hc c p).hit_continuous hc (R:=hitSet hc c p) (X:=endpoint hc c p)
      (fun _ h' => h') u hu
  have hq := e.dst_mem (endpoint hc c p u)
  obtain ⟨G,hG,h₁,⟨d⟩⟩ := MetricVolume.branch_chart (F:=endpoint hc c p) (R:=hitSet hc c p)
    (P:=e.src u) (Q:=Q) (e.src_mem u) hq (e.source_orth u) (e.target_orth _)
    ht h₀ ((hc'.tendsto.eventually (eventually_mem_set.mpr (Q.open_source.mem_nhds hq))).and ha)
  exact e.regular_of_chart hc c p hu hs hG h₁ d

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

/-- 命中集可以不是开集。终点微分定理仍给出真正的开集延拓。 -/
theorem branch_exists {u : Dir} (hu : u ∈ hitSet hc c p) :
    ∃ ψ : Space 3 → Space 3, ContDiffAt ℝ 1 ψ (e.src u u) ∧
      ∀ᶠ v in 𝓝[hitSet hc c p] u, ψ (e.src u v) =
        e.dst (endpoint hc c p u) (endpoint hc c p v) := by
  let X := endpoint hc c p
  let P := e.src u
  let W := fun a => (P.symm a : Space 4)
  have hx : ∀ v ∈ hitSet hc c p, Hits (polarAt hc c p).toFlow v (X v) := fun _ hv => hv
  obtain ⟨B,τ,q,_,_,_,_,_,hq,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hx hu
  obtain ⟨T,hT⟩ := e.project (X u)
  have hX := (polarAt_full hc c p).hit_continuous hc hx u hu
  have hl : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 4) := congrArg Subtype.val hl
  have hq' : ContDiffAt ℝ 1 q (W (P u)) := hw.symm ▸ hq
  have h₁ : ContDiffAt ℝ 1 (T ∘ (q ∘ W)) (P u) :=
    T.contDiff.contDiffAt.comp _ (hq'.comp _ (e.smooth u))
  refine ⟨_,h₁,?_⟩
  filter_upwards [he,hX.tendsto.eventually hT,
    mem_nhdsWithin_of_mem_nhds (P.open_source.mem_nhds (e.src_mem u))] with v hv h₁ hv'
  change T (q ((P.symm (P v)):Space 4)) = _
  rw [P.left_inv hv']
  exact (congrArg T hv.2.2).trans h₁.symm

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

theorem regular_iff_branch {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {ψ : Space 3 → Space 3} (hd : ContDiffAt ℝ 1 ψ (e.src u u))
    (ha : ∀ᶠ v in 𝓝[hitSet hc c p] u,
      ψ (e.src u v) = e.dst (endpoint hc c p u) (endpoint hc c p v)) :
    u ∈ e.regularSet hc c p ↔ (fderiv ℝ ψ (e.src u u)).det ≠ 0 := by
  refine ⟨fun h => ?_,fun hn => e.regular_of_extension hc c p hu hs hd hn ha⟩
  have hh : hitSet hc c p ∈ 𝓝 u :=
    mem_of_superset (isOpen_interior.mem_nhds h) (fun _ hv => (interior_subset hv).1)
  rw [nhdsWithin_eq_nhds.mpr hh] at ha
  let P := e.src u
  have ht : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht₁ := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [P.left_inv (e.src_mem u)] at ht₁
  have he : ψ =ᶠ[𝓝 (P u)] e.expr hc c p u := by
    filter_upwards [P.open_target.mem_nhds (P.map_source (e.src_mem u)),ht.eventually ha] with v hv hv'
    change ψ (P (P.symm v)) = _ at hv'
    rw [P.right_inv hv] at hv'
    exact hv'
  rw [he.fderiv_eq]
  exact (interior_subset h).2.2

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

/-- 正则像以外的非极点，有多个最短原像或局部延拓的临界原像。 -/
theorem omitted {x : (I4).boundary M} (hx : x ≠ p)
    (hb : x ∉ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p) :
    ∃ u ∈ hitSet hc c p, endpoint hc c p u = x ∧
      ((∃ v, Hits (polarAt hc c p).toFlow v x ∧ v ≠ u) ∨
        ∃ ψ : Space 3 → Space 3, ContDiffAt ℝ 1 ψ (e.src u u) ∧
          (∀ᶠ v in 𝓝[hitSet hc c p] u, ψ (e.src u v) = e.dst x (endpoint hc c p v)) ∧
          (fderiv ℝ ψ (e.src u u)).det = 0) := by
  obtain ⟨u,_,he⟩ := arrival_exists hc c p x hx
  change endpoint hc c p u = x at he
  have hu : u ∈ hitSet hc c p := hit_of_ne hc c p (u:=u) (he.symm ▸ hx)
  refine ⟨u,hu,he,?_⟩
  by_cases h : ∃ v, Hits (polarAt hc c p).toFlow v x ∧ v ≠ u
  · exact Or.inl h
  have hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u := by
    rw [he]
    exact fun v hv => Classical.byContradiction fun hn => h ⟨v,hv,hn⟩
  obtain ⟨ψ,hd,ha⟩ := e.branch_exists hc c p hu
  refine Or.inr ⟨ψ,hd,by rw [← he]; exact ha,?_⟩
  by_contra hn
  have hm := (e.regular_iff_branch hc c p hu hs hd ha).mpr hn
  rw [← e.directions hc c p] at hm
  exact hb ⟨u,hm,(e.agrees hc c p hm).trans he⟩

end ExitCoordinates
end BoundaryArea.Four
end
