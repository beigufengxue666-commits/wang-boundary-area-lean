import BoundaryArea.RegularBranch

/-! 固定一张延拓图同时处理附近所有唯一命中的遗漏方向。利用欧氏换元公式和可数覆盖证明相应终点零测。 -/
noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

/-- 局部图不用在每个邻点仍正交，只须在一组开邻域上有固定的距离比较。 -/
theorem lower_in_chart [FiniteDimensional ℝ E]
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    {U : Set X} {V : Set Y} {ψ : E → E} {G : X → Y}
    (hp : Between 2 U P id) (hq : Between 2 V Q id)
    (ho : IsOpen U) (hx : x ∈ U) (hs : x ∈ P.source)
    (hd : ContDiffAt ℝ 1 ψ (P x)) (hn : (fderiv ℝ ψ (P x)).det ≠ 0)
    (ha : ∀ u ∈ U, G u ∈ V ∧ Q (G u) = ψ (P u)) :
    ∃ K : ℝ, 0 < K ∧ ∃ W ∈ 𝓝 x, ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ K * dist (G u) (G v) := by
  let L := fderiv ℝ ψ (P x)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  let B := OpenPartialHomeomorph.refl E
  have hid (z : E) : OrthogonalChart B z := by
    refine ⟨continuousAt_id,fun k hk => ⟨univ,univ_mem,?_⟩⟩
    intro u _ v _
    have h : dist u v ≤ (k:ℝ) * dist u v :=
      le_mul_of_one_le_left dist_nonneg (show (1:ℝ) ≤ k from hk.le)
    exact ⟨h,h⟩
  let d : Charts E ψ (P x) |L.det| :=
    ⟨B,B,A,mem_univ _,mem_univ _,hid _,hid _,hd.hasStrictFDerivAt le_rfl,rfl⟩
  obtain ⟨k,hk,W,hw,hW⟩ := d.distance_lower hd.continuousAt
  refine ⟨2*(k*2),by positivity,_,inter_mem (ho.mem_nhds hx)
    ((P.continuousAt hs).preimage_mem_nhds hw),?_⟩
  intro u hu v hv
  have h₁ := (hp u hu.1 v hv.1).2
  have h₂ := (hq _ (ha u hu.1).1 _ (ha v hv.1).1).1
  rw [(ha u hu.1).2,(ha v hv.1).2] at h₂
  simp only [id_eq,NNReal.coe_ofNat,mul_assoc] at h₁ h₂ ⊢
  have h₃ := (hW (P u) hu.2 (P v) hv.2).trans (mul_le_mul_of_nonneg_left h₂ hk.le)
  exact h₁.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

open TopologicalSpace
omit [MetricSpace Y] in
theorem null_image_of_local [SecondCountableTopology X] [MeasurableSpace Y]
    {μ : Measure Y} (h : ∀ x ∈ R, ∃ U ∈ 𝓝 x, μ (F '' (R ∩ U)) = 0) :
    μ (F '' R) = 0 := by
  choose U hu hl using (fun x : R => h x x.property)
  let W := fun x : R => interior (U x)
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable W (fun _ => isOpen_interior)
  have hs : F '' R ⊆ ⋃ i ∈ T, F '' (R ∩ U i) := by
    rintro _ ⟨x,hx,rfl⟩
    have hm : x ∈ ⋃ i ∈ T, W i := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨i,hi,x,⟨hx,interior_subset hx'⟩,rfl⟩
  exact measure_mono_null hs ((measure_biUnion_null_iff hT).mpr fun i _ => hl i)

omit [MetricSpace X] in
theorem null_in_chart [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (he : finrank ℝ E = m)
    {P : X → E} {Q : Y → E} {ψ : E → E} {V : Set Y}
    (hq : Between 2 V Q id) (ha : ∀ u ∈ R, F u ∈ V ∧ Q (F u) = ψ (P u))
    (hd : ∀ u ∈ R, ContDiffAt ℝ 1 ψ (P u) ∧ (fderiv ℝ ψ (P u)).det = 0) :
    μH[(m:ℝ)] (F '' R) = 0 := by
  haveI : (μH[(m:ℝ)] : Measure E).IsAddHaarMeasure := by rw [← he]; infer_instance
  have hl : μH[(m:ℝ)] (ψ '' (P '' R)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f':=fderiv ℝ ψ)
    · rintro _ ⟨u,hu,rfl⟩
      exact ((hd u hu).1.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    · rintro _ ⟨u,hu,rfl⟩
      exact (hd u hu).2
  have hb : ∀ x ∈ R, ∀ y ∈ R, dist (F x) (F y) ≤ (↑(2:ℝ≥0):ℝ) * dist ((ψ ∘ P) x) ((ψ ∘ P) y) := by
    intro x hx y hy
    have ht := (hq _ (ha x hx).1 _ (ha y hy).1).2
    rw [(ha x hx).2,(ha y hy).2] at ht
    exact ht
  have h := compare (m:=m) hb
  rw [image_comp,hl,mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem null_bad_patch [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (he : finrank ℝ E = m)
    {S : Set X} (hs : S ⊆ R) (hx : x ∈ S) (hc : ContinuousWithinAt F R x)
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hn : F x ∈ Q.source)
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    {ψ : E → E} (hd : ContDiffAt ℝ 1 ψ (P x))
    (ha : ∀ᶠ u in 𝓝[R] x, ψ (P u) = Q (F u))
    (bad : ∀ v ∈ S, ∀ G : X → Y, ContinuousAt G v → G =ᶠ[𝓝[R] v] F →
      ∀ K : ℝ, 0 < K → ∀ W ∈ 𝓝 v,
        (∀ y ∈ W, ∀ z ∈ W, dist y z ≤ K * dist (G y) (G z)) → False) :
    ∃ U ∈ 𝓝 x, μH[(m:ℝ)] (F '' (S ∩ U)) = 0 := by
  obtain ⟨A,hA,hP⟩ := hp.2 2 (by norm_num)
  obtain ⟨V,hV,hQ⟩ := hq.2 2 (by norm_num)
  let G := Q.symm ∘ ψ ∘ P
  have h₀ : ψ (P x) = Q (F x) := by
    have h := mem_of_mem_nhdsWithin (hs hx) ha
    exact h
  have htx : ψ (P x) ∈ Q.target := h₀.symm ▸ Q.map_source hn
  have hG : ContinuousAt G x :=
    ((Q.continuousAt_symm htx).comp hd.continuousAt).comp hp.1
  have hx' : G x = F x := by simp only [G,comp_apply,h₀,Q.left_inv hn]
  have h₁ : ∀ᶠ v in 𝓝 x, v ∈ R → G v = F v := by
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [ha,hc.preimage_mem_nhdsWithin (Q.open_source.mem_nhds hn)] with v hv hv'
    simp only [G,comp_apply,hv,Q.left_inv hv']
  have h₂ : ∀ᶠ v in 𝓝 x, v ∈ A ∧ v ∈ P.source ∧ ψ (P v) ∈ Q.target ∧
      G v ∈ V ∧ ContDiffAt ℝ 1 ψ (P v) ∧ (v ∈ R → G v = F v) := by
    filter_upwards [hA,P.open_source.mem_nhds hm,
      (hd.continuousAt.comp hp.1).preimage_mem_nhds (Q.open_target.mem_nhds htx),
      hG.preimage_mem_nhds (show V ∈ 𝓝 (G x) by rwa [hx']),
      hp.1.eventually (hd.eventually (by norm_num)),h₁] with v a b d f g l
    exact ⟨a,b,d,f,g,l⟩
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp h₂
  have h₃ (u : X) (hu : u ∈ U) : G u ∈ V ∧ Q (G u) = ψ (P u) :=
    ⟨(hU hu).2.2.2.1,Q.right_inv (hU hu).2.2.1⟩
  refine ⟨U,ho.mem_nhds hu,null_in_chart he (P:=P) (ψ:=ψ) hQ ?_ ?_⟩
  · intro u h
    rw [← (hU h.2).2.2.2.2.2 (hs h.1)]
    exact h₃ u h.2
  intro v hv
  have hv₀ := hU hv.2
  have hv₁ := hv₀.2.2.2.2.1
  refine ⟨hv₁,?_⟩
  by_contra hdet
  obtain ⟨k,hk,W,hw,hW⟩ := lower_in_chart (P:=P) (Q:=Q) (G:=G) (U:=U)
    (fun _ hy _ hz => hP _ (hU hy).1 _ (hU hz).1) hQ ho hv.2 hv₀.2.1 hv₁ hdet h₃
  apply bad v hv.1 G _ _ k hk W hw hW
  · exact ((Q.continuousAt_symm hv₀.2.2.1).comp hv₁.continuousAt).comp (P.continuousAt hv₀.2.1)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv.2),self_mem_nhdsWithin] with y hy hy'
    exact (hU hy).2.2.2.2.2 hy'

end BoundaryArea.MetricVolume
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

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

/-- 使用延拓在邻域内的统一距离下界足以使唯一命中方向处于正则集内部。 -/
theorem regular_of_lower {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I4).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {K : ℝ} (hk : 0 < K) {U : Set Dir} (hm : U ∈ 𝓝 u)
    (hU : ∀ v ∈ U, ∀ w ∈ U, dist v w ≤ K * dist (G v) (G w)) :
    u ∈ e.regularSet hc c p := by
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
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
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

def missed : Set Dir := {u | u ∈ hitSet hc c p ∧
    (∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u) ∧
    u ∉ e.regularSet hc c p}

variable [MeasurableSpace M] [BorelSpace M]

theorem critical_null :
    μH[(3:ℝ)] (endpoint hc c p '' e.missed hc c p) = 0 := by
  have he : Module.finrank ℝ (Space 3) = 3 := by simp [Space]
  have hc' : ContinuousOn (endpoint hc c p) (hitSet hc c p) :=
    (polarAt_full hc c p).hit_continuous hc (fun _ hv => hv)
  apply MetricVolume.null_image_of_local
  intro u hu
  obtain ⟨ψ,hd,ha⟩ := e.branch_exists hc c p hu.1
  have ht := MetricVolume.null_bad_patch he (P:=e.src u) (Q:=e.dst (endpoint hc c p u))
    (S:=e.missed hc c p) (fun _ h => h.1) hu (hc' u hu.1)
    (e.src_mem u) (e.dst_mem _) (e.source_orth u) (e.target_orth _) hd ha
    (fun v hv _ hG h₁ k hk W hw hW => hv.2.2 (e.regular_of_lower hc c p hv.1 hv.2.1 hG h₁ hk hw hW))
  simpa using ht

theorem full_of_unique
    (h : ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)),
      {u : Dir | Hits (polarAt hc c p).toFlow u x}.Subsingleton) :
    ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)),
      x ∈ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p := by
  haveI := Measure.noAtoms_hausdorff (X:=((I4).boundary M)) (show (0:ℝ) < 3 by norm_num)
  have h₀ : ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)), x ≠ p := by
    rw [ae_iff]; simp
  have h₁ : ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)),
      x ∉ endpoint hc c p '' e.missed hc c p := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using e.critical_null hc c p
  filter_upwards [h,h₀,h₁] with x hs hx hn
  obtain ⟨u,_,he⟩ := arrival_exists hc c p x hx
  change endpoint hc c p u = x at he
  have hu : u ∈ hitSet hc c p := hit_of_ne hc c p (u:=u) (he.symm ▸ hx)
  have hs' : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u := by
    have hm : Hits (polarAt hc c p).toFlow u x := he ▸ (show Hits _ u (endpoint hc c p u) from hu)
    rw [he]
    exact fun _ hv => hs hv hm
  have hm : u ∈ e.regularSet hc c p := by
    by_contra hq
    exact hn ⟨u,⟨hu,hs',hq⟩,he⟩
  rw [← e.directions hc c p] at hm
  exact ⟨u,hm,(e.agrees hc c p hm).trans he⟩

end ExitCoordinates
end BoundaryArea.Four
end
