import BoundaryArea.DistanceChart

/-! 由度量下的正交标架和半空间模型构造实际的边界正交坐标。 -/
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

variable {p : (I4).boundary M} {c : Dir}

theorem target_plane (p : (I4).boundary M) (c : Dir) :
    ∃ (L : Space 4 ≃L[ℝ] Space 4) (T : Space 4 →L[ℝ] Space 3) (B : Space 3 →L[ℝ] Space 4),
      (∀ v, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L v) (L v) = ‖v‖^2) ∧
      (∀ z, height4.h (B z) = 0 ∧ T (B z) = z) ∧
      ∀ w, height4.h w = 0 → B (T w) = w ∧ ‖T w‖ = ‖L.symm w‖ := by
  haveI := dim_four
  obtain ⟨L,hL,_,he⟩ := pole_axis (p:=p) (G:=metricIn I4 (p:M)) (fun _ _ => rfl) c
  let R : Plane c ≃ₗᵢ[ℝ] Space 3 :=
    ((stdOrthonormalBasis ℝ (Plane c)).reindex (finCongr (plane_dim (m:=3) c))).repr
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Plane c).orthogonalProjection.comp L.symm.toContinuousLinearMap)
  let B := L.toContinuousLinearMap.comp
    ((Plane c).subtypeL.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have h₀ : ‖height4.raw (p:M)‖⁻¹ ≠ 0 := by
    intro hh
    have h := he c
    rw [Angle.self,hh,zero_mul] at h
    exact one_ne_zero h
  refine ⟨L,T,B,fun v => (hL v v).trans (real_inner_self_eq_norm_sq v),?_,?_⟩
  · intro z
    let v := R.symm z
    have hv : inner ℝ (v:Space 4) (c:Space 4) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
    constructor
    · rw [he] at hv
      exact (mul_eq_zero.mp hv).resolve_left h₀
    · change R ((Plane c).orthogonalProjection (L.symm (L (v:Space 4)))) = z
      rw [L.symm_apply_apply,Submodule.orthogonalProjection_mem_subspace_eq_self]
      exact R.apply_symm_apply z
  · intro w hw
    have hm : L.symm w ∈ Plane c := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [he,L.apply_symm_apply,hw,mul_zero]
    let v : Plane c := ⟨L.symm w,hm⟩
    have ht : T w = R v := by
      change R ((Plane c).orthogonalProjection (v:Space 4)) = _
      rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    rw [ht,R.norm_map]
    refine ⟨?_,rfl⟩
    change L (R.symm (R v) : Space 4) = w
    rw [R.symm_apply_apply]
    exact L.apply_symm_apply w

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
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 1 M]

theorem target_open (p : (I4).boundary M)
    (T : Space 4 →L[ℝ] Space 3) (B : Space 3 →L[ℝ] Space 4)
    (hb : ∀ z, height4.h (B z) = 0 ∧ T (B z) = z)
    (ht : ∀ w, height4.h w = 0 → B (T w) = w)
    (U : Set ((I4).boundary M)) (hu : U ∈ 𝓝 p) :
    (fun y : (I4).boundary M => T (extChartAt I4 (p:M) (y:M))) '' U ∈
      𝓝 (T (extChartAt I4 (p:M) (p:M))) := by
  let φ := extChartAt I4 (p:M)
  let q := T (φ (p:M))
  have he : B q = φ (p:M) := ht _ (height4.zero_height p)
  have hl : Tendsto B (𝓝 q) (𝓝 (φ (p:M))) := by
    rw [← he]; exact B.continuous.continuousAt
  have hr : Tendsto B (𝓝 q) (𝓝[range I4] (φ (p:M))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hl,Eventually.of_forall fun z => ?_⟩
    rw [height4.model]
    exact (hb z).1.ge
  obtain ⟨r,hr',hU⟩ := Metric.mem_nhds_iff.mp hu
  have hd : Tendsto (fun z => φ.symm (B z)) (𝓝 q) (𝓝 (p:M)) := by
    have h := (continuousAt_extChartAt_symm (I:=I4) (p:M)).tendsto.comp hl
    rwa [(extChartAt I4 (p:M)).left_inv (mem_extChartAt_source _)] at h
  filter_upwards [hr (extChartAt_target_mem_nhdsWithin (I:=I4) (p:M)),
      hd (ball_mem_nhds _ hr')] with z hz hdist
  have hq : φ (φ.symm (B z)) = B z := φ.right_inv hz
  have hy : φ.symm (B z) ∈ (I4).boundary M := by
    apply (wall_chart (φ.map_target hz)).mpr
    change height4.h (φ (φ.symm (B z))) = 0
    rw [hq]; exact (hb z).1
  refine ⟨⟨_,hy⟩,hU hdist,?_⟩
  change T (φ (φ.symm (B z))) = z
  rw [hq]; exact (hb z).2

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

theorem target_coordinates (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M) :
    ∃ P : OpenPartialHomeomorph ((I4).boundary M) (Space 3), p ∈ P.source ∧
      MetricVolume.OrthogonalChart P p ∧
      ∃ T : Space 4 →L[ℝ] Space 3, ∀ᶠ y in 𝓝 p, P y = T (extChartAt I4 (p:M) (y:M)) := by
  haveI : IsManifold I4 1 M := IsManifold.of_le (n:=3) (by norm_num)
  obtain ⟨L,T,B,hL,hB,hT⟩ := target_plane p c
  let φ := extChartAt I4 (p:M)
  let f := fun y : (I4).boundary M => T (φ (y:M))
  have hf : MetricVolume.OrthogonalChart f p := by
    have hh : ContinuousAt (fun y : (I4).boundary M => φ (y:M)) p :=
      (continuousAt_extChartAt (I:=I4) (p:M)).comp continuous_subtype_val.continuousAt
    refine ⟨T.continuous.continuousAt.comp hh,?_⟩
    intro K hK
    have hk : 1 < (K:ℝ) := by exact_mod_cast hK
    obtain ⟨U,hU,hs,h⟩ := chart_between (wall_short hc) (p:M) L hL hk
    refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,?_⟩
    intro a ha b hb
    have ha' : height4.h (φ (a:M)) = 0 := (wall_chart (hs ha)).mp a.property
    have hb' : height4.h (φ (b:M)) = 0 := (wall_chart (hs hb)).mp b.property
    have he : dist (f a) (f b) = dist (L.symm (φ (a:M))) (L.symm (φ (b:M))) := by
      unfold f
      rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
      exact (hT _ (by rw [map_sub,ha',hb',sub_zero])).2
    rw [he]
    exact h _ ha _ hb
  obtain ⟨P,hp,he⟩ := orthogonal_local hf (target_open p T B hB (fun _ hv => (hT _ hv).1))
  exact ⟨P,hp,by rw [he]; exact hf,T,Eventually.of_forall fun y => congrFun he y⟩

def naturalCoordinates (hc : (height4.boundaryForm M).lower 1) (c : Dir) : ExitCoordinates M where
  src u := (source_coordinates u).choose
  dst x := (target_coordinates hc c x).choose
  src_mem u := (source_coordinates u).choose_spec.1
  dst_mem x := (target_coordinates hc c x).choose_spec.1
  source_orth u := (source_coordinates u).choose_spec.2.1
  target_orth x := (target_coordinates hc c x).choose_spec.2.1
  smooth u := (source_coordinates u).choose_spec.2.2
  project x := (target_coordinates hc c x).choose_spec.2.2

end BoundaryArea.Four
end
