import BoundaryArea.AreaCoverage

/-! 从任意接近 1 的两点距离界和开性构造坐标，以球冠投影给出光滑逆。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem orthogonal_local {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {f : X → Y}
    (h : OrthogonalChart f x) (hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)) :
    ∃ P : OpenPartialHomeomorph X Y, x ∈ P.source ∧ ⇑P = f := by
  classical
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨U,hU,hu⟩ := h.2 2 (by norm_num)
  let S := interior U
  let V := interior (f '' S)
  let g := Function.invFunOn f S
  have hs : x ∈ S := mem_interior_iff_mem_nhds.mpr hU
  have hV : V ⊆ f '' S := interior_subset
  have hi : InjOn f S := by
    intro a ha b hb hab
    have e := (hu a (interior_subset ha) b (interior_subset hb)).2
    apply dist_le_zero.mp
    simpa only [id,hab,dist_self,mul_zero] using e
  have hg : ∀ y ∈ V, g y ∈ S ∧ f (g y) = y := by
    intro y hy
    exact ⟨Function.invFunOn_mem (hV hy),Function.invFunOn_eq (hV hy)⟩
  have hf : ContinuousOn f S := by
    apply LipschitzOnWith.continuousOn (K := 2)
    exact LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
      (hu a (interior_subset ha) b (interior_subset hb)).1
  refine ⟨{ toFun := f
            invFun := g
            source := S ∩ f ⁻¹' V
            target := V
            map_source' := fun _ ha => ha.2
            map_target' := fun y hy => ⟨(hg y hy).1,show f (g y) ∈ V by rw [(hg y hy).2]; exact hy⟩
            left_inv' := fun a ha => hi (hg _ ha.2).1 ha.1 (hg _ ha.2).2
            right_inv' := fun y hy => (hg y hy).2
            open_source := hf.isOpen_inter_preimage isOpen_interior isOpen_interior
            open_target := isOpen_interior
            continuousOn_toFun := hf.mono inter_subset_left
            continuousOn_invFun := ?_ },⟨hs,mem_interior_iff_mem_nhds.mpr
             (hop S (isOpen_interior.mem_nhds hs))⟩,rfl⟩
  apply LipschitzOnWith.continuousOn (K := 2)
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have he := (hu _ (interior_subset (hg y hy).1) _ (interior_subset (hg z hz).1)).2
  rwa [(hg y hy).2,(hg z hz).2] at he

end BoundaryArea.Four
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem cap_orthogonal (x : Dir) : OrthogonalChart (Angle.drop x) x := by
  refine ⟨(drop_lip x).continuous.continuousAt,fun K hk => ?_⟩
  have hk' : 1 < (K:ℝ) := by exact_mod_cast hk
  let r : ℝ := 1 - (K:ℝ)⁻¹
  have hr : 0 < r := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk')
  refine ⟨ball x r,ball_mem_nhds _ hr,?_⟩
  intro y hy z hz
  change dist (Angle.drop x y) (Angle.drop x z) ≤ K * dist y z ∧
    dist y z ≤ K * dist (Angle.drop x y) (Angle.drop x z)
  refine ⟨((drop_lip x).dist_le_mul y z).trans
    (mul_le_mul_of_nonneg_right (by simpa using hk'.le) dist_nonneg),?_⟩
  have h : 2 * inner ℝ ((y:Space 4)-(z:Space 4)) (x:Space 4) =
      (dist z x - dist y x) * (dist z x + dist y x) := by
    rw [inner_sub_left,mul_comm (dist z x - _),← sq_sub_sq]
    linarith only [dot_dist x y,dot_dist x z]
  have hl : |2 * inner ℝ ((y:Space 4)-(z:Space 4)) (x:Space 4)| ≤ dist y z * (2*r) := by
    rw [h,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have h₁ := abs_dist_sub_le z y x
    rw [dist_comm z y] at h₁
    exact mul_le_mul h₁ (show dist z x + dist y x ≤ 2*r by
      linarith only [mem_ball.mp hz,mem_ball.mp hy]) (by positivity) dist_nonneg
  have hw : dist y z ≤ dist (Angle.drop x y) (Angle.drop x z) +
      |inner ℝ ((y:Space 4)-(z:Space 4)) (x:Space 4)| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,drop_dist,sq_abs]
    linarith only [show 0 ≤ 2 * dist (Angle.drop x y) (Angle.drop x z) *
      |inner ℝ ((y:Space 4)-(z:Space 4)) (x:Space 4)| by positivity]
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hl
  dsimp [r] at hl
  apply (inv_mul_le_iff₀ (zero_lt_one.trans hk')).mp
  linarith only [hw,hl]

end BoundaryArea.Four
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem source_coordinates (x : Dir) :
    ∃ P : OpenPartialHomeomorph Dir (Space 3), x ∈ P.source ∧
      OrthogonalChart P x ∧ ContDiffAt ℝ 1 (fun z => (P.symm z : Space 4)) (P x) := by
  haveI := dim_four
  let L : Plane x ≃ₗᵢ[ℝ] Space 3 :=
    ((stdOrthonormalBasis ℝ (Plane x)).reindex (finCongr (plane_dim (m:=3) x))).repr
  let f := L ∘ Angle.drop x
  have ho : OrthogonalChart f x := by
    refine ⟨L.continuous.continuousAt.comp (cap_orthogonal x).1,fun K hK => ?_⟩
    obtain ⟨U,hU,hu⟩ := (cap_orthogonal x).2 K hK
    refine ⟨U,hU,fun y hy z hz => ?_⟩
    simpa only [f,Function.comp_apply,L.isometry.dist_eq] using hu y hy z hz
  have hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) := by
    intro U hU
    rw [show f = L ∘ Angle.drop x from rfl,image_comp]
    exact L.toHomeomorph.isOpenMap.image_mem_nhds (drop_open_at x U hU)
  obtain ⟨P,hx,hP⟩ := orthogonal_local ho hop
  refine ⟨P,hx,by rw [hP]; exact ho,?_⟩
  let j : Space 3 →L[ℝ] Space 4 :=
    (Plane x).subtypeL.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r : Space 3 → ℝ := fun z => 1 - inner ℝ z z
  let G : Space 3 → Space 4 := fun z => j z + Real.sqrt (r z) • (x:Space 4)
  have h₀ : P x = 0 := by
    have hd : Angle.drop x x = 0 := by ext; simp [Angle.drop,Angle.self]
    rw [hP,show f x = L (Angle.drop x x) from rfl,hd,map_zero]
  have hr : r (P x) ≠ 0 := by simp [r,h₀]
  have hg : ContDiffAt ℝ 1 G (P x) :=
    j.contDiff.contDiffAt.add (((contDiffAt_const.sub (contDiffAt_id.inner ℝ
      contDiffAt_id)).sqrt hr).smul contDiffAt_const)
  apply hg.congr_of_eventuallyEq
  have hp : ∀ᶠ z in 𝓝 (P x), 0 < inner ℝ (P.symm z : Space 4) (x:Space 4) := by
    have hs : ContinuousAt (fun z => inner ℝ (P.symm z : Space 4) (x:Space 4)) (P x) :=
      (continuous_subtype_val.continuousAt.comp
      (P.continuousAt_symm (P.map_source hx))).inner (continuousAt_const (y:=(x:Space 4)))
    exact hs.eventually (lt_mem_nhds (by dsimp; rw [P.left_inv hx,Angle.self]; norm_num))
  filter_upwards [hp,P.open_target.mem_nhds (P.map_source hx)] with z hz ht
  let y := P.symm z
  have he : z = L (Angle.drop x y) := by
    change z = f y
    rw [← hP]; exact (P.right_inv ht).symm
  have hj : j z = (Angle.drop x y : Space 4) := by
    change (L.symm z : Space 4) = _
    rw [he,L.symm_apply_apply]
  have hq : r z = (inner ℝ (y:Space 4) (x:Space 4))^2 := by
    rw [show r z = 1 - inner ℝ z z from rfl,real_inner_self_eq_norm_sq,he,L.norm_map]
    change 1 - ‖(y:Space 4) - inner ℝ (y:Space 4) (x:Space 4) • (x:Space 4)‖^2 = _
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,Angle.unit,Angle.unit,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  unfold G
  rw [hj,hq,Real.sqrt_sq hz.le]
  exact (sub_add_cancel _ _).symm

end BoundaryArea.Four
end
