import SmoothRigidity

/-! 黎曼等距的逆向判别。微分同胚保持内点，保持内积则保持长度。 -/
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Metric Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.SmoothRigidity
open LC Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace H' N]

theorem maps_interior (e : M ≃ₘ⟮I, J⟯ N) {p : M} (hp : p ∈ I.interior M) :
    e p ∈ J.interior N := by
  let x := extChartAt I p p
  let y := extChartAt J (e p) (e p)
  let F := extChartAt J (e p) ∘ e ∘ (extChartAt I p).symm
  let G := extChartAt I p ∘ e.symm ∘ (extChartAt J (e p)).symm
  have h₀ : range I ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hp
  have h₁ : F x = y := by
    simp only [F,x,Function.comp_apply,(extChartAt I p).left_inv (mem_extChartAt_source p),y]
  have hF : ContDiffAt ℝ ∞ F x := (contMDiffAt_iff.mp (e.contMDiff p)).2.contDiffAt h₀
  have hG : ContDiffWithinAt ℝ ∞ G (range J) (F x) := by
    rw [h₁]
    have h := (contMDiffAt_iff.mp (e.symm.contMDiff (e p))).2
    rw [e.symm_apply_apply] at h
    exact h
  have hs : ∀ᶠ z in 𝓝 x, F z ∈ range J := Eventually.of_forall fun _ => mem_range_self _
  have hh : G ∘ F =ᶠ[𝓝 x] id := by
    have ht : Tendsto (extChartAt I p).symm (𝓝 x) (𝓝 p) := by
      have ht := (continuousAt_extChartAt_symm (I:=I) p).tendsto
      rwa [(extChartAt I p).left_inv (mem_extChartAt_source p)] at ht
    have hu : (extChartAt I p).target ∈ 𝓝 x :=
      by rw [← nhdsWithin_eq_nhds.mpr h₀]; exact extChartAt_target_mem_nhdsWithin (I:=I) p
    filter_upwards [hu,(e.continuous.continuousAt.tendsto.comp ht)
      (extChartAt_source_mem_nhds (I:=J) (e p))] with z hz hz'
    change e ((extChartAt I p).symm z) ∈ (extChartAt J (e p)).source at hz'
    simp only [Function.comp_apply,F,G]
    rw [(extChartAt J (e p)).left_inv hz',e.symm_apply_apply,(extChartAt I p).right_inv hz]
    rfl
  have hd := hF.hasStrictFDerivAt (by simp)
  have hc := (hG.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasFDerivAt
    x hd.hasFDerivAt hs
  have he := (hc.congr_of_eventuallyEq hh.symm).unique (hasFDerivAt_id x)
  have hi : Function.Injective (fderiv ℝ F x).toLinearMap := by
    intro a b hab
    have ha := DFunLike.congr_fun he a
    have hb := DFunLike.congr_fun he b
    change fderiv ℝ F x a = fderiv ℝ F x b at hab
    rw [ContinuousLinearMap.comp_apply,hab] at ha
    exact ha.symm.trans hb
  haveI := FiniteDimensional.complete ℝ E
  change y ∈ interior (range J)
  rw [mem_interior_iff_mem_nhds,← h₁,← hd.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi))]
  exact hs
end BoundaryArea.SmoothRigidity
end

noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Metric Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.SmoothRigidity
open LC Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] {p : M}
open MeasureTheory

omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [IsRiemannianManifold I M] in
theorem length_image {F : M → E} (hf : ContMDiff I 𝓘(ℝ,E) ∞ F)
    (he : ∀ (p : M) (u v : TangentSpace I p),
      inner ℝ (show E from mfderiv I 𝓘(ℝ,E) F p u) (show E from mfderiv I 𝓘(ℝ,E) F p v) =
        inner ℝ u v)
    {γ : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) :
    pathELength 𝓘(ℝ,E) (F ∘ γ) 0 1 = pathELength I γ 0 1 := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  dsimp only
  rw [mfderiv_comp_mfderivWithin _ ((hf (γ t)).mdifferentiableAt (by simp))
    (hc.mdifferentiableOn le_rfl t ht) hu]
  let v := mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1
  let z : E := mfderiv I 𝓘(ℝ,E) F (γ t) v
  have h : inner ℝ z z = inner ℝ v v := he _ v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have hn : ‖z‖ = ‖v‖ := by nlinarith only [h,norm_nonneg z,norm_nonneg v]
  rw [enorm_tangentSpace_vectorSpace]
  change ‖z‖ₑ = ‖v‖ₑ
  simp only [enorm, nnnorm, hn]

section
variable {r : ℝ} {hr : 0 < r} (e : M ≃ₘ⟮I, disk E hr⟯ closedBall (0:E) r)

omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] in
theorem inside (x : M) :
    x ∈ I.interior M ↔ (e x : E) ∈ ball (0:E) r := by
  have hs : range (disk E hr) = closedBall (0:E) r := Subtype.range_coe
  have hz : e x ∈ (disk E hr).interior (closedBall (0:E) r) ↔ (e x : E) ∈ ball (0:E) r := by
    change (e x : E) ∈ interior (range (disk E hr)) ↔ _
    rw [hs,interior_closedBall _ hr.ne']
  rw [← hz]
  refine ⟨maps_interior e,fun h => ?_⟩
  simpa only [e.symm_apply_apply] using maps_interior e.symm h

omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] in
theorem disk_map :
    ContMDiff I 𝓘(ℝ,E) ∞ (fun q => (e q : E)) := by
  intro q
  exact contMDiffAt_iff.mpr ⟨(continuous_subtype_val.comp e.continuous).continuousAt,
    (contMDiffAt_iff.mp (e.contMDiff q)).2⟩

omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] in
theorem lift_segment (x y : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) ∧
      pathELength 𝓘(ℝ,E) ((fun q => (e q : E)) ∘ γ) 0 1 = edist (e x) (e y) := by
  let l := ContinuousAffineMap.lineMap (R:=ℝ) (e x : E) (e y : E)
  have hm : MapsTo l (Icc 0 1) (closedBall (0:E) r) := by
    apply mapsTo_iff_image_subset.mpr
    simp only [l,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap]
    exact (convex_closedBall _ _).segment_subset (e x).property (e y).property
  let a := clip hr ∘ l
  let γ := e.symm ∘ a
  have hd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,E) 1 l (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr (ContinuousAffineMap.contDiff _)).contMDiffOn
  have ha : ContMDiffOn 𝓘(ℝ) (disk E hr) 1 a (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm (I:=disk E hr) (e x)).comp hd (by
      rw [extChartAt_target,show range (disk E hr) = closedBall (0:E) r from Subtype.range_coe]
      exact fun t ht => ⟨mem_univ _,hm ht⟩)
  refine ⟨γ,?_,?_,(e.symm.contMDiff.of_le (by simp)).comp_contMDiffOn ha,?_⟩
  · have h : a 0 = e x := Subtype.ext ((clip_eq hr (hm (left_mem_Icc.mpr zero_le_one))).trans
      (by simp [l,ContinuousAffineMap.coe_lineMap_eq]))
    exact (congrArg e.symm h).trans (e.symm_apply_apply x)
  · have h : a 1 = e y := Subtype.ext ((clip_eq hr (hm (right_mem_Icc.mpr zero_le_one))).trans
      (by simp [l,ContinuousAffineMap.coe_lineMap_eq]))
    exact (congrArg e.symm h).trans (e.symm_apply_apply y)
  have h : EqOn ((fun q => (e q : E)) ∘ γ) l (Icc 0 1) := by
    intro t ht
    exact (congrArg Subtype.val (e.apply_symm_apply (a t))).trans (clip_eq hr (hm ht))
  rw [pathELength_congr h,pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin,enorm_tangentSpace_vectorSpace]
  exact lintegral_fderiv_lineMap_eq_edist

omit [FiniteDimensional ℝ E] [IsManifold I 3 M] in
theorem isometry_of_pullback
    (he : ∀ (p : M) (u v : TangentSpace I p),
      let F : M → E := fun q => e q
      inner ℝ (show E from mfderiv I 𝓘(ℝ,E) F p u) (show E from mfderiv I 𝓘(ℝ,E) F p v) =
        inner ℝ u v) : Isometry e := by
  let F : M → E := fun q => e q
  have hf : ContMDiff I 𝓘(ℝ,E) ∞ F := disk_map e
  intro x y
  apply le_antisymm
  · change edist (F x) (F y) ≤ edist x y
    rw [IsRiemannianManifold.out (I:=I) x y,IsRiemannianManifold.out (I:=𝓘(ℝ,E)) (F x) (F y)]
    apply le_of_forall_gt
    intro b hb
    obtain ⟨γ,ha,hz,hc,hl⟩ := exists_lt_of_riemannianEDist_lt hb
    have hd := (hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp_contMDiffOn hc
    refine (riemannianEDist_le_pathELength hd (congrArg F ha) (congrArg F hz) zero_le_one).trans_lt ?_
    rwa [length_image hf he hc]
  obtain ⟨γ,ha,hz,hc,hl⟩ := lift_segment e x y
  rw [IsRiemannianManifold.out (I:=I)]
  exact (riemannianEDist_le_pathELength hc ha hz zero_le_one).trans_eq
    ((length_image hf he hc).symm.trans hl)
end

omit [IsManifold I 3 M] in
theorem pure_iff {r : ℝ} (hr : 0 < r) :
    (∃ e : M ≃ₘ⟮I, disk E hr⟯ closedBall (0:E) r,
      Isometry e ∧ (fun x => (e x : E)) '' (I.boundary M) = sphere (0:E) r ∧
      ∀ (p : M) (u v : TangentSpace I p),
        let F : M → E := fun x => e x
        inner ℝ (show E from mfderiv I 𝓘(ℝ,E) F p u) (show E from mfderiv I 𝓘(ℝ,E) F p v) =
          inner ℝ u v) ↔
    ∃ e : M ≃ₘ⟮I, disk E hr⟯ closedBall (0:E) r,
      ∀ (p : M) (u v : TangentSpace I p),
        let F : M → E := fun x => e x
        inner ℝ (show E from mfderiv I 𝓘(ℝ,E) F p u) (show E from mfderiv I 𝓘(ℝ,E) F p v) =
          inner ℝ u v := by
  constructor
  · rintro ⟨e,_,_,h⟩
    exact ⟨e,h⟩
  rintro ⟨e,h⟩
  refine ⟨e,isometry_of_pullback e h,?_,h⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← ModelWithCorners.compl_interior] at hx
    apply mem_sphere.mpr
    refine le_antisymm (mem_closedBall.mp (e x).property) (not_lt.mp ?_)
    intro h
    exact hx ((inside e x).mpr (mem_ball.mpr h))
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,mem_closedBall.mpr (mem_sphere.mp hz).le⟩
    have heq : (e x : E) = z := congrArg Subtype.val hx
    refine ⟨x,?_,heq⟩
    rw [← ModelWithCorners.compl_interior]
    intro h
    have hi' := (inside e x).mp h
    rw [heq] at hi'
    exact (mem_sphere.mp hz).not_lt (mem_ball.mp hi')


variable [smooth : IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]

variable [CompactSpace M] (w : StrictWall I M)
include w smooth in
theorem round_iff {r : ℝ} (hr : 0 < r) :
    (∃ e : M ≃ᵢ closedBall (0:E) r,
      ∀ x : M, x ∈ I.interior M ↔ (e x : E) ∈ ball (0:E) r) ↔
    ∃ e : M ≃ₘ⟮I, disk E hr⟯ closedBall (0:E) r,
      Isometry e ∧ (fun x => (e x : E)) '' (I.boundary M) = sphere (0:E) r ∧
      ∀ (p : M) (u v : TangentSpace I p),
        let F : M → E := fun x => e x
        inner ℝ (show E from mfderiv I 𝓘(ℝ,E) F p u) (show E from mfderiv I 𝓘(ℝ,E) F p v) =
          inner ℝ u v := by
  rw [pure_iff hr]
  constructor
  · rintro ⟨e,_⟩
    let g : M ≃ₘ⟮I, disk E hr⟯ closedBall (0:E) r :=
      ⟨e.toEquiv,smooth_forward w hr e,smooth_backward w hr e⟩
    exact ⟨g,pullback w (isometry_subtype_coe.comp e.isometry)⟩
  rintro ⟨e,he⟩
  exact ⟨⟨e.toEquiv,isometry_of_pullback e he⟩,inside e⟩
end BoundaryArea.SmoothRigidity
end


/-! 从原始黎曼度量、Ricci 非负与边界第二基本形式下界出发的等号刚性。 -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

namespace BoundaryArea.RiemannianArea
open LC Intrinsic Four SmoothRigidity
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
    [Nonempty ((I4).boundary M)]

local instance two : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

/-- 同时给出全局距离、边界像和切空间内积的等式。 -/
theorem boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I4 x, ∀ e : Fin 4 → TangentSpace I4 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I4 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I4).boundary M, ∀ v : TangentSpace I4 (x:M),
      height4.h (coframe I4 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height4.raw (x:M)‖⁻¹ * height4.h
        (gammaOn (metricIn I4 (x:M)) (range I4) (extChartAt I4 (x:M) (x:M))
          (coframe I4 (x:M) v) (coframe I4 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    A ≤ S / k^3 ∧ (A = S / k^3 ↔
      ∃ e : M ≃ₘ⟮I4, disk (Space 4) (one_div_pos.mpr hk)⟯ closedBall (0:Space 4) (1/k),
        Isometry e ∧
        (fun x => (e x : Space 4)) '' ((I4).boundary M) = sphere (0:Space 4) (1/k) ∧
        ∀ (p : M) (u v : TangentSpace I4 p),
          let F : M → Space 4 := fun x => e x
          inner ℝ (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p u)
            (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p v) = inner ℝ u v) := by
  have hb := intrinsic_boundary_area4 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I4 M := hi
  intro hc
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hw : StrictWall I4 M := by
    refine ⟨height4.h,?_,height4.model,height4.zero_height,?_⟩
    · refine ⟨EuclideanSpace.single (0:Fin 4) (1:ℝ),?_⟩
      change EuclideanSpace.single (0:Fin 4) (1:ℝ) 0 = 1
      simp [EuclideanSpace.single_apply]
    intro x v hv ht
    let a := (coframe I4 (x:M)).symm v
    have ha : coframe I4 (x:M) a = v := (coframe I4 (x:M)).apply_symm_apply v
    have hn : a ≠ 0 := by
      intro h
      exact hv (ha.symm.trans (by rw [h,map_zero]))
    have h := hc x a (by rw [ha]; exact ht)
    rw [ha] at h
    exact pos_of_mul_pos_right ((mul_pos hk (pow_pos (norm_pos_iff.mpr hn) 2)).trans_le h)
      (by positivity)
  obtain ⟨ha,he⟩ := hb hr ((Rescale.wall_iff (M:=M) (k:=k)).mp hc)
  have hp : 0 < k ^ 3 := pow_pos hk _
  refine ⟨(le_div_iff₀ hp).mpr (by rwa [mul_comm]), ?_⟩
  rw [eq_div_iff hp.ne', mul_comm _ (k^3), he]
  exact round_iff hw (one_div_pos.mpr hk)

/-- 仅用光滑微分同胚和拉回内积等式刻画等号。 -/
theorem riemannian_boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I4 x, ∀ e : Fin 4 → TangentSpace I4 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I4 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I4).boundary M, ∀ v : TangentSpace I4 (x:M),
      height4.h (coframe I4 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height4.raw (x:M)‖⁻¹ * height4.h
        (gammaOn (metricIn I4 (x:M)) (range I4) (extChartAt I4 (x:M) (x:M))
          (coframe I4 (x:M) v) (coframe I4 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    A ≤ S / k^3 ∧ (A = S / k^3 ↔
      ∃ e : M ≃ₘ⟮I4, disk (Space 4) (one_div_pos.mpr hk)⟯ closedBall (0:Space 4) (1/k),
        ∀ (p : M) (u v : TangentSpace I4 p),
          let F : M → Space 4 := fun x => e x
          inner ℝ (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p u)
            (show Space 4 from mfderiv I4 𝓘(ℝ,Space 4) F p v) = inner ℝ u v) := by
  have hb := boundary_area (M:=M) hk hr
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I4 M := hi
  intro hc
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨ha,he⟩ := hb hc
  exact ⟨ha,he.trans (pure_iff (I:=I4) (M:=M) (one_div_pos.mpr hk))⟩

end BoundaryArea.RiemannianArea
end
