import BoundaryArea.InverseExit

/-! 将出口微分通过逆函数定理转回终点。在正则像上得到弦长与初方向的局部一阶正则性和切向导数的严格界。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem transfer_regular {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : OpenPartialHomeomorph X (Space 3)} {Q : OpenPartialHomeomorph Y (Space 3)}
    {u : X} (hp : u ∈ P.source) {X₀ : X → Y} (hq : X₀ u ∈ Q.source)
    (hx : ContinuousAt X₀ u)
    {w : Y → F} {f : Space 3 → Space 3} (he : f = Q ∘ X₀ ∘ P.symm)
    (hc : ContDiffAt ℝ 1 f (P u)) (hn : (fderiv ℝ f (P u)).det ≠ 0)
    (hw : ContDiffAt ℝ 1 (w ∘ X₀ ∘ P.symm) (P u)) :
    ContDiffAt ℝ 1 (w ∘ Q.symm) (Q (X₀ u)) := by
  let L := fderiv ℝ f (P u)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have hd : HasFDerivAt f (A : Space 3 →L[ℝ] Space 3) (P u) :=
    (hc.differentiableAt le_rfl).hasFDerivAt
  let T := ContDiffAt.toOpenPartialHomeomorph f hc hd le_rfl
  have ht : P u ∈ T.source := hc.mem_toOpenPartialHomeomorph_source hd le_rfl
  have hf : T (P u) = Q (X₀ u) := by
    change f (P u) = _
    rw [he,Function.comp_apply,Function.comp_apply,P.left_inv hp]
  have hb : ContDiffAt ℝ 1 (⇑T.symm) (T (P u)) :=
    T.contDiffAt_symm (T.map_source ht) (f₀':=A)
      (by rw [T.left_inv ht]; exact hd) (by rw [T.left_inv ht]; exact hc)
  rw [← hf]
  have h₁ : ContDiffAt ℝ 1 ((w ∘ X₀ ∘ P.symm) ∘ T.symm) (T (P u)) :=
    ContDiffAt.comp _ (by rw [T.left_inv ht]; exact hw) hb
  apply h₁.congr_of_eventuallyEq
  have h₂ : Tendsto T.symm (𝓝 (T (P u))) (𝓝 (P u)) := by
    have h := hb.continuousAt.tendsto
    rwa [T.left_inv ht] at h
  have h₃ : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have h := (P.continuousAt_symm (P.map_source hp)).tendsto
    rwa [P.left_inv hp] at h
  have h₄ := hx.tendsto.comp (h₃.comp h₂)
  filter_upwards [T.open_target.mem_nhds (T.map_source ht),
    h₄ (Q.open_source.mem_nhds hq)] with a ha hu
  have h : Q (X₀ (P.symm (T.symm a))) = a := by
    have hg : f (T.symm a) = a := T.right_inv ha
    rw [he] at hg
    exact hg
  exact congrArg w ((congrArg Q.symm h.symm).trans (Q.left_inv hu))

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

variable [CompactSpace M] (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M)

open ExitCoordinates

def arrivalData (x : (I4).boundary M) : ℝ × Space 4 :=
  (dist p x,(firstDirection hc c p x : Space 4))

theorem regular_arrival {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    let Q := (naturalCoordinates hc c).dst x
    ContDiffAt ℝ 1 (arrivalData hc c p ∘ Q.symm) (Q x) := by
  let e := naturalCoordinates hc c
  let X := endpoint hc c p
  obtain ⟨u,hu,rfl⟩ := hx
  rw [show landing hc c (exitMatrix hc c) p u = X u from e.agrees hc c p hu]
  let P := e.src u
  let Q := e.dst (X u)
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := hu
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]; exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (polarAt hc c p).toFlow v (X v) := by
    intro v hv
    have h := e.actual_hit hc c p hv
    rwa [e.agrees hc c p hv] at h
  have hN := hR.mem_nhds hU
  have hX : ContinuousAt X u :=
    ((polarAt_full hc c p).hit_continuous hc hE).continuousAt hN
  have h₀ : u ∈ interior (hitSet hc c p) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset hN hE)
  have hdet : (e.linear hc c p u).det ≠ 0 := by
    rw [show R = _ from e.directions hc c p] at hU
    exact (interior_subset hU).2.2
  apply transfer_regular (P:=P) (Q:=Q) (X₀:=X) (e.src_mem u) (e.dst_mem _) hX
    (f:=e.expr hc c p u) rfl (e.expr_smooth hc c p h₀) hdet
  obtain ⟨_,τ,_,_,_,_,_,ht,_,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hE hU
  let W := fun a => (P.symm a : Space 4)
  have hP : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 4) := congrArg Subtype.val hP
  have hτ : ContDiffAt ℝ 1 τ (W (P u)) := hw.symm ▸ ht
  have h₁ : ContDiffAt ℝ 1 (fun a => (τ (W a),W a)) (P u) :=
    (hτ.comp _ (e.smooth u)).prodMk (e.smooth u)
  apply h₁.congr_of_eventuallyEq
  have h₂ : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht' := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hP] at ht'
  rw [nhdsWithin_eq_nhds.mpr hN] at he
  filter_upwards [h₂.eventually he,h₂ hN] with a ha hv
  have hmem : X (P.symm a) ∈ regularImage hc c p := ⟨_,hv,e.agrees hc c p hv⟩
  have hdir := ((first_direction_spec hc c p hmem).2 _).mp (hE _ hv)
  exact Prod.ext ha.1.symm (congrArg Subtype.val hdir.symm)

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

variable [CompactSpace M] (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M)

theorem regular_distance {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    ContDiffAt ℝ 1 (fun z => dist (p:M) ((extChartAt I4 (x:M)).symm (wall z)))
      (projectWall (extChartAt I4 (x:M) (x:M))) := by
  haveI : IsManifold I4 1 M := IsManifold.of_le (n:=3) (by norm_num)
  haveI : IsContMDiffRiemannianBundle I4 2 (Space 4) (fun y : M => TangentSpace I4 y) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  let φ := extChartAt I4 (x:M)
  let a := projectWall (φ (x:M))
  let e := naturalCoordinates hc c
  let Q := e.dst x
  have hq : x ∈ Q.source := e.dst_mem x
  obtain ⟨T,hT⟩ := e.project x
  have h₀ : wall a = φ (x:M) := wall_project ((wall_chart (mem_extChartAt_source (x:M))).mp x.property)
  have h₁ : T (wall a) = Q x := by rw [h₀]; exact hT.self_of_nhds.symm
  have h₂ : ContDiffAt ℝ 1 (arrivalData hc c p ∘ Q.symm) ((T ∘ wall) a) := by
    rw [Function.comp_apply,h₁]
    exact regular_arrival hc c p hx
  have h₃ := (h₂.comp a (T.contDiff.contDiffAt.comp _ wall.contDiff.contDiffAt)).fst
  apply h₃.congr_of_eventuallyEq
  obtain ⟨U,j,K,hj,ho,hU,hw⟩ := differentiable_patch x
  obtain ⟨b,hb,hbx⟩ := mem_of_mem_nhds hU
  have hba : b = a := by
    have he := (hw b hb).2.2
    rw [hbx] at he
    change b = projectWall (extChartAt I4 (x:M) (x:M))
    rw [he]
    rfl
  subst b
  have hl : Tendsto j (𝓝 a) (𝓝 x) := by
    have ht := (hj.continuousOn.continuousAt (ho.mem_nhds hb)).tendsto
    rwa [hbx] at ht
  filter_upwards [ho.mem_nhds hb,hl.eventually hT,hl (Q.open_source.mem_nhds hq)] with z hz ht hs
  have he : Q.symm (T (wall z)) = j z := by
    rw [← (hw z hz).2.2,← ht]; exact Q.left_inv hs
  change dist (p:M) (φ.symm (wall z)) = dist (p:M) (Q.symm (T (wall z)):M)
  rw [he,(hw z hz).1]

theorem regular_wall_diff {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    WallDiff (p:M) x :=
  wallDiff_of_chart (q:=x) (mem_extChartAt_source (x:M))
    ((regular_distance hc c p hx).differentiableAt le_rfl)

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tangential_strict {G : Form E} (hg : Positive G)
    {h : E →L[ℝ] ℝ} {w a : E} (hw : G w w = 1) (hi : 0 < h w)
    (ht : h a = 0) (ha : a ≠ 0) : (-G w a)^2 < G a a := by
  have hn : a - G w a • w ≠ 0 := by
    intro he
    have e := congrArg h (sub_eq_zero.mp he)
    rw [map_smul,smul_eq_mul,ht] at e
    have hz := (mul_eq_zero.mp e.symm).resolve_right hi.ne'
    rw [hz,zero_smul,sub_zero] at he
    exact ha he
  have hp := hg.pos _ hn
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hw,hg.symm a w] at hp
  linarith only [hp]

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

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M)

theorem regular_gradient {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    let φ := extChartAt I4 (x:M)
    let G := metricIn I4 (x:M) (φ (x:M))
    let S := {a | height4.h a = 0}
    ∃ (A : Space 4 →L[ℝ] ℝ) (w : Space 4),
      HasFDerivWithinAt (fun z => dist (p:M) (φ.symm z)) A S (φ (x:M)) ∧
      G w w = 1 ∧ 0 < height4.h w ∧ (∀ a ∈ S, A a = -G w a) ∧
      ∀ a ∈ S, a ≠ 0 → (A a)^2 < G a a := by
  let A := polarAt hc c p
  let u := firstDirection hc c p x
  have hu : Hits A.toFlow u x := ((first_direction_spec hc c p hx).2 u).mpr rfl
  have hd := regular_wall_diff hc c p hx
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (extChartAt I4 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  let l := dist (p:M) (x:M)
  let β := fun (θ : Dir) (s : ℝ) => A.F ((l-s) • (θ:Space 4))
  have hl : 0 < l := hu.1
  have hseg (θ : Dir) (hθ : Hits A.toFlow θ x) : UnitSegment (β θ) l :=
    hθ.unit.backwards le_rfl le_rfl
  have h₀ (θ : Dir) (hθ : Hits A.toFlow θ x) : β θ 0 = (x:M) := by
    simp only [β,l,sub_zero,hθ.2.2]
  have h₁ (θ : Dir) : β θ l = (p:M) := by simp only [β,sub_self,zero_smul,A.origin]
  unfold WallDiff at hd
  have hlast (θ : Dir) (hθ : Hits A.toFlow θ x) :=
    d.last_direction he hg' height4.model (height4.zero_height x)
      (height_bent hc x he hm) hl (hseg θ hθ) (h₀ θ hθ) (h₁ θ) _ hd.hasFDerivWithinAt
  obtain ⟨w,hw,hw',ha,_⟩ := hlast u hu
  have he' := he (show extChartAt I4 (x:M) (x:M) ∈ range I4 from mem_range_self _)
  refine ⟨_,w,hd.hasFDerivWithinAt,he' ▸ hw,hw',?_,?_⟩
  · intro a ht
    rw [ha a ht,he']
  · intro a ht hn
    rw [ha a ht,← he']
    exact tangential_strict hm.pos hw hw' ht hn

end BoundaryArea.Four
end
