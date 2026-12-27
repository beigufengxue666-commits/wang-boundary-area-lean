import Eight.Setup

/-! 八维非负角权的半球归一化。直接使用反射不变性，不需要球面密度公式。 -/
noncomputable section
set_option maxHeartbeats 2800000
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
variable {t : ℝ}

def anglePoly (z : ℝ) := 5 + 2*z^2 - 10*z^4 - 10*z^6 + 21*z^8
def w (z : ℝ) := 2 * anglePoly z / 625

theorem w_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < w x := by
  have hc : 0 ≤ x^4*(1-x^2) := mul_nonneg (by positivity) (by nlinarith [hx.1,hx.2])
  unfold w anglePoly
  linarith only [sq_nonneg (21*x^4-10),hc,sq_nonneg x]

@[fun_prop] theorem w_meas : Measurable w := by unfold w anglePoly; fun_prop
def Φ (t : ℝ) := -3*t^7/625 - t^5/7500 + 47*t^3/15000 + 3*t/8000
def Φ' (t : ℝ) := -21*t^6/625 - t^4/1500 + 47*t^2/5000 + 3/8000

theorem Φ_diff (_ht : |t| ≤ 1) : HasDerivAt Φ (Φ' t) t := by
  have h := ((((((hasDerivAt_id' t).pow 7).const_mul (-3)).div_const 625).sub
    (((hasDerivAt_id' t).pow 5).div_const 7500)).add
    ((((hasDerivAt_id' t).pow 3).const_mul 47).div_const 15000)).add
    (((hasDerivAt_id' t).const_mul 3).div_const 8000)
  convert h using 1
  unfold Φ'
  norm_num
  ring

theorem Φ_cont (ht : |t| ≤ 1) : ContinuousAt Φ t := (Φ_diff ht).continuousAt
theorem Φ'_cont (_ht : |t| ≤ 1) : ContinuousAt Φ' t := by unfold Φ'; fun_prop
theorem Φ_id (_ht : |t| ≤ 1) : (1-t^2)*Φ' t - 7*t*Φ t = w |t| - 1/64 := by
  unfold Φ' Φ w anglePoly
  rw [show |t|^8 = (|t|^2)^4 by ring,show |t|^6 = (|t|^2)^3 by ring,
      show |t|^4 = (|t|^2)^2 by ring,sq_abs]
  ring

end BoundaryArea.Eighth
end
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eight
open Intrinsic Angle

def referenceDir : Dir :=
  ⟨EuclideanSpace.single (0:Fin 8) (1:ℝ),by simp⟩

end BoundaryArea.Eight

namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

def coord (i : Fin 8) (u : Dir) : ℝ := (u : Space 8) i

theorem norm_dir (u : Dir) : ‖(u:Space 8)‖ = 1 := by
  simp

theorem coord_abs (i : Fin 8) (u : Dir) : |coord i u| ≤ 1 := by
  simpa [norm_dir,coord] using PiLp.norm_apply_le (u:Space 8) i

theorem coord_ref (u : Dir) :
    inner ℝ (u:Space 8) (referenceDir:Space 8) = coord 0 u := by
  simp [referenceDir,EuclideanSpace.inner_single_right,coord]

@[fun_prop] theorem coord_cont (i : Fin 8) : Continuous (coord i) := by
  exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

def ax (i : Fin 7) (t : ℝ) : Space 8 :=
  EuclideanSpace.single i.succ (1:ℝ) + t • (referenceDir:Space 8)

theorem ax_succ (i : Fin 7) (t : ℝ) : ax i t i.succ = 1 := by
  simp [ax,referenceDir,EuclideanSpace.single_apply]

theorem ax_zero (i : Fin 7) (t : ℝ) : ax i t 0 = t := by
  simp [ax,referenceDir,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero i)]

theorem ax_inner (i : Fin 7) (t : ℝ) (x : Space 8) :
    inner ℝ (ax i t) x = x i.succ + t*x 0 := by
  simp [ax,referenceDir,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]

def flip (i : Fin 7) (t : ℝ) (u : Dir) : Dir :=
  ⟨-((Submodule.span ℝ {ax i t}).reflection (u:Space 8)), by
    simp [Dir,UnitDir]⟩

theorem flip_iso (i : Fin 7) (t : ℝ) : Isometry (flip i t) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Subtype.dist_eq,flip]

theorem flip_surj (i : Fin 7) (t : ℝ) : Function.Surjective (flip i t) := by
  intro x
  refine ⟨flip i t x,Subtype.ext ?_⟩
  simp [flip,Submodule.reflection_reflection]

def proj (i : Fin 7) (t : ℝ) (u : Dir) :=
  (coord i.succ u + t*coord 0 u)/(1+t^2)

theorem flip_coord (i : Fin 7) (t : ℝ) (u : Dir) (j : Fin 8) :
    coord j (flip i t u) = coord j u - 2*proj i t u*ax i t j := by
  have h : ‖ax i t‖^2 = 1+t^2 := by
    rw [← real_inner_self_eq_norm_sq,ax_inner,ax_succ,ax_zero,sq]
  simp [coord,flip,Submodule.reflection_singleton_apply,ax_inner,h,proj]
  ring

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

def pc (i : Fin 7) (t : ℝ) (u : Dir) :=
    (coord 0 u*(1+t^2)-(coord i.succ u+t*coord 0 u)*(2*t))/(1+t^2)^2

def Y (i : Fin 7) (t : ℝ) (u : Dir) := coord i.succ (flip i t u)
def Z (i : Fin 7) (t : ℝ) (u : Dir) := coord 0 (flip i t u)

def rot (i : Fin 7) (t : ℝ) (u : Dir) := Y i t u * Φ (Z i t u)
def drot (i : Fin 7) (t : ℝ) (u : Dir) :=
    -2*pc i t u*Φ (Z i t u) +
    Y i t u*(Φ' (Z i t u)*(-2*(pc i t u*t+proj i t u)))

theorem dproj (i : Fin 7) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => proj i x u) (pc i t u) t := by
  have I := hasDerivAt_id' t
  convert ((I.mul_const (coord 0 u)).const_add (coord i.succ u)).div
    ((I.pow 2).const_add 1) (by change 1+t^2 ≠ 0; positivity) using 1
  norm_num [pc]

theorem dY (i : Fin 7) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => Y i x u) (-2*pc i t u) t := by
  simp only [Y,flip_coord,ax_succ,mul_one]
  convert ((dproj i t u).const_mul 2).const_sub (coord i.succ u) using 1
  ring

theorem dZ (i : Fin 7) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => Z i x u) (-2*(pc i t u*t+proj i t u)) t := by
  simp only [Z,flip_coord,ax_zero]
  convert (((dproj i t u).const_mul 2).mul (hasDerivAt_id' t)).const_sub (coord 0 u) using 1
  ring

theorem rot_diff (i : Fin 7) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => rot i x u) (drot i t u) t := by
  have h := Φ_diff (t:=Z i t u) (coord_abs 0 (flip i t u))
  have e := h.comp t (dZ i t u)
  exact (dY i t u).mul e

theorem rot_zero (i : Fin 7) (u : Dir) :
    drot i 0 u = 2*(coord i.succ u ^ 2*Φ' (coord 0 u) - coord 0 u*Φ (coord 0 u)) := by
  simp [drot,pc,proj,Y,Z,flip_coord,ax_zero,ax_succ]
  ring

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

theorem Y_cont (i : Fin 7) : Continuous (fun p : ℝ × Dir => Y i p.1 p.2) := by
  simp only [Y,flip_coord,ax_succ,proj]
  fun_prop (disch := intros; positivity)

theorem Z_cont (i : Fin 7) : Continuous (fun p : ℝ × Dir => Z i p.1 p.2) := by
  simp only [Z,flip_coord,ax_zero,proj]
  fun_prop (disch := intros; positivity)

theorem rot_cont (i : Fin 7) : Continuous (fun p : ℝ × Dir => rot i p.1 p.2) := by
  apply (Y_cont i).mul
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (Φ_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt

theorem drot_cont (i : Fin 7) : Continuous (fun p : ℝ × Dir => drot i p.1 p.2) := by
  have H : Continuous (fun p : ℝ × Dir => Φ (Z i p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Φ_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt
  have K : Continuous (fun p : ℝ × Dir => Φ' (Z i p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Φ'_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt
  have Yc := Y_cont i
  unfold drot pc proj
  fun_prop (disch := intros; positivity)

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

abbrev Ω : Measure Dir := μH[(7:ℝ)]

theorem Ω_finite : IsFiniteMeasure Ω := by
  haveI := dim_eight
  exact sphere_finite (E:=Space 8) (m:=7)

theorem Ω_compact : CompactSpace Dir :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space 8) 1)

theorem Ω_int {f : Dir → ℝ} (hf : Continuous f) : Integrable f Ω := by
  haveI := Ω_finite
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Ω_pres {e : Dir → Dir} (he : Isometry e) (hs : Function.Surjective e) :
    MeasurePreserving e Ω Ω := by
  refine ⟨he.continuous.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply he.continuous.measurable hS]
  simpa [hs.range_eq] using he.hausdorffMeasure_preimage (d:=(7:ℝ)) (.inr hs) S

theorem Ω_inv {e : Dir → Dir} (he : Isometry e) (hs : Function.Surjective e) (f : Dir → ℝ) :
    (∫ u, f (e u) ∂Ω) = ∫ u, f u ∂Ω := by
  exact (Ω_pres he hs).integral_comp he.isClosedEmbedding.measurableEmbedding f

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

theorem rot_int (i : Fin 7) : Integrable (drot i 0) Ω ∧ (∫ u, drot i 0 u ∂Ω) = 0 := by
  haveI := Ω_finite
  have ins (t : ℝ) : Continuous (fun u : Dir => (t,u)) :=
    continuous_const.prodMk continuous_id
  have H (t : ℝ) : Continuous (rot i t) :=
    by have h := (rot_cont i).comp (ins t); exact h
  have K : Continuous (drot i 0) :=
    by have h := (drot_cont i).comp (ins 0); exact h
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_univ (X:=Dir))).exists_bound_of_continuousOn (drot_cont i).continuousOn
  have hb : ∀ᵐ u ∂Ω, ∀ t ∈ ball (0:ℝ) 1, ‖drot i t u‖ ≤ C := by
    refine Eventually.of_forall fun u t ht => hC (t,u) ⟨?_,mem_univ _⟩
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    exact abs_le.mp ht.le
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=Ω) (F:=rot i) (F':=drot i) (bound:=fun _ => C) zero_lt_one
    (Eventually.of_forall fun r => (H r).aestronglyMeasurable)
    (Ω_int (H 0)) K.aestronglyMeasurable hb (integrable_const C)
    (Eventually.of_forall fun u t _ => rot_diff i t u)
  let f := fun u => coord i.succ u * Φ (coord 0 u)
  have he : (fun t => ∫ u, rot i t u ∂Ω) = fun _ : ℝ => ∫ u, f u ∂Ω :=
    funext fun t => Ω_inv (flip_iso i t) (flip_surj i t) f
  refine ⟨hi.1,?_⟩
  have hd := hi.2
  rw [he] at hd
  exact hd.unique (hasDerivAt_const (0:ℝ) _)


end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

theorem sum_coords (u : Dir) : ∑ i : Fin 7, (coord i.succ u)^2 = 1 - (coord 0 u)^2 := by
  have H := congrArg (fun t : ℝ => t^2) (norm_dir u)
  change ‖(u:Space 8)‖^2 = (1:ℝ)^2 at H
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_succ] at H
  simp only [Real.norm_eq_abs,sq_abs] at H
  unfold coord
  linarith only [H]

theorem sum_rot (u : Dir) :
    ∑ i : Fin 7, drot i 0 u = 2*(w |coord 0 u| - 1/64) := by
  simp only [rot_zero, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_coords,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Φ_id (coord_abs 0 u)]
  ring

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

theorem wang_cont : Continuous (fun u : Dir => w |coord 0 u|) := by
  unfold w anglePoly
  fun_prop

theorem full_norm : (∫ u, (w |coord 0 u| - 1/64) ∂Ω) = 0 := by
  have H : (∫ u, ∑ i : Fin 7, drot i 0 u ∂Ω) = 0 := by
    rw [integral_finset_sum _ (fun i _ => (rot_int i).1)]
    exact Finset.sum_eq_zero (fun i _ => (rot_int i).2)
  simp only [sum_rot, integral_const_mul] at H
  linarith

theorem hemi_norm :
    (∫ u, w |coord 0 u| - 1/64 ∂directions 7 referenceDir) = 0 := by
  haveI := dim_eight
  haveI := Ω_finite
  let f := fun u : Dir => w |coord 0 u| - 1/64
  let k := (facing referenceDir).indicator f
  have hk : Integrable k Ω :=
    ((Ω_int wang_cont).sub (integrable_const _)).indicator (facing_open _).measurableSet
  have hs : Function.Surjective (antipode (E:=Space 8)) :=
    fun u => ⟨antipode u,Subtype.ext (neg_neg (u:Space 8))⟩
  have hne : ∀ᵐ u ∂Ω, coord 0 u ≠ 0 := by
    rw [ae_iff]
    have H := equator_zero (m:=7) referenceDir
    simpa [coord_ref] using H
  have he : f =ᵐ[Ω] fun u => k u + k (antipode u) := by
    filter_upwards [hne] with u hu
    have hm : ∀ x : Dir, x ∈ facing referenceDir ↔ 0 < coord 0 x := by
      intro x
      simp only [facing,mem_setOf_eq,coord_ref]
    have hc : coord 0 (antipode u) = -coord 0 u := rfl
    rcases lt_or_gt_of_ne hu with h|h
    · simp [k,hm,hc,h,h.not_gt,f]
    simp [k,hm,h,hc,h.not_gt,f]
  have hl := integral_congr_ae he
  have hi := ((Ω_pres antipode_iso hs).integrable_comp hk.aestronglyMeasurable).mpr hk
  change Integrable (fun u => k (antipode u)) Ω at hi
  rw [integral_add hk hi,Ω_inv antipode_iso hs k] at hl
  have hf : (∫ u, f u ∂Ω) = 0 := full_norm
  have h : (∫ u, k u ∂Ω) = 0 := by linarith
  unfold k at h
  rw [integral_indicator (facing_open _).measurableSet] at h
  exact h

theorem ang_norm :
    (∫ u, 128 * w (inner ℝ (u:Space 8) (referenceDir:Space 8))
      ∂directions 7 referenceDir) = 2 * (directions 7 referenceDir).real univ := by
  haveI := dim_eight
  haveI := dir_finite (m:=7) referenceDir
  have h := hemi_norm
  have hw : Integrable (fun u => w |coord 0 u|) (directions 7 referenceDir) := (Ω_int wang_cont).restrict
  rw [integral_sub hw (integrable_const (1/64:ℝ)),
    integral_const,smul_eq_mul] at h
  have e : (fun u : Dir => w (inner ℝ (u:Space 8) (referenceDir:Space 8))) =ᵐ[
      directions 7 referenceDir] fun u => w |coord 0 u| := by
    filter_upwards [ae_restrict_mem (μ:=Ω) (facing_open referenceDir).measurableSet] with u hu
    change 0 < inner ℝ (u:Space 8) (referenceDir:Space 8) at hu
    rw [coord_ref] at hu ⊢
    rw [abs_of_pos hu]
  rw [integral_const_mul,integral_congr_ae e]
  linarith

end BoundaryArea.Eighth
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eighth
open Eight Intrinsic Angle

def rayCos (u : Dir) := inner ℝ (u:Space 8) (referenceDir:Space 8)

theorem cos_face {u : Dir} (hu : u ∈ facing referenceDir) :
    rayCos u ∈ Ioc (0:ℝ) 1 := by
  refine ⟨hu,?_⟩
  rw [rayCos,coord_ref]
  exact (le_abs_self _).trans (coord_abs 0 u)

theorem cos_ae : ∀ᵐ u ∂directions 7 referenceDir, rayCos u ∈ Ioc (0:ℝ) 1 :=
  (ae_restrict_mem (μ:=Ω) (facing_open referenceDir).measurableSet).mono fun _ h => cos_face h

theorem ang_int :
    Integrable (fun u => 128*w (rayCos u)) (directions 7 referenceDir) := by
  have hi : Integrable (fun u => w |coord 0 u|) (directions 7 referenceDir) :=
    (Ω_int wang_cont).restrict
  apply (hi.const_mul 128).congr
  filter_upwards [cos_ae] with u hu
  change 128*w |coord 0 u| = 128*w (rayCos u)
  rw [← coord_ref, ← rayCos,abs_of_pos hu.1]

end BoundaryArea.Eighth
end
