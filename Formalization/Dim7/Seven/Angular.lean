import Seven.Comparison

/-! 通过六个球面反射族对半球上的角权进行归一化。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def φ (t : ℝ) := t*G t/2-t^4/10-t^2/20-1/60+
    (1/(t+1))/160+(1/(t+1))^2/160+(1/(t+1))^3/240

def φ' (t : ℝ) := (G t+t*G1 t)/2 - 4*t^3/10-2*t/20 -
    (1/(t+1))^2/160-2*(1/(t+1))^3/160-3*(1/(t+1))^4/240

theorem φ_zero : φ 0 = 0 := by norm_num [φ]

theorem φ_diff (ht : t ∈ UnitI) : HasDerivAt φ (φ' t) t := by
  have I := hasDerivAt_id' t
  have R := (I.add_const 1).inv (by linarith [ht.1])
  have D := ((((I.mul (dom ht).d0).div_const 2).sub ((I.pow 4).div_const 10)).sub
    ((I.pow 2).div_const 20)).sub_const (1/60)
  unfold φ
  simp only [one_div]
  convert (((D.add (R.div_const 160)).add
    ((R.pow 2).div_const 160)).add ((R.pow 3).div_const 240)) using 1
  · ext y; simp [one_div]
  unfold φ'
  norm_num
  have h : 0 < t+1 := by linarith [ht.1]
  field_simp
  ring

theorem φ_id (ht : t ∈ UnitI) :
    (1-t^2)*φ' t - 6*t*φ t = w t - 1/32 := by
  have h : 0 < t+1 := by linarith [ht.1]
  unfold φ φ' w
  field_simp
  ring

theorem φ'_cont (ht : t ∈ UnitI) : ContinuousAt φ' t := by
  have h : t+1 ≠ 0 := by linarith [ht.1]
  have h₀ := (dom ht).d0.continuousAt
  have h₁ := (dom ht).d1.continuousAt
  unfold φ'
  fun_prop (disch := first | assumption | norm_num)

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

variable {t : ℝ}

def Φ (t : ℝ) := if 0 ≤ t then φ t else -φ (-t)
def Φ' (t : ℝ) := φ' |t|

theorem Φ_diff (ht : |t| ≤ 1) : HasDerivAt Φ (Φ' t) t := by
  have h := φ_diff (show |t| ∈ UnitI from ⟨abs_nonneg _,ht⟩)
  unfold Φ'
  rcases lt_trichotomy t 0 with h₁|rfl|h₁
  · rw [abs_of_neg h₁] at h ⊢
    have he : HasDerivAt (fun x => -φ (-x)) (φ' (-t)) t := by
      simpa [Function.comp_def] using (h.comp t (hasDerivAt_id' t).neg).neg
    exact he.congr_of_eventuallyEq ((gt_mem_nhds h₁).mono fun _ hu => if_neg (not_le.mpr hu))
  · rw [abs_zero] at h ⊢
    have he : HasDerivAt (fun x => -φ (-x)) (φ' 0) 0 := by
      simpa [Function.comp_def] using
        ((show HasDerivAt φ (φ' 0) (-(0:ℝ)) by simpa using h).comp 0 (hasDerivAt_id' (0:ℝ)).neg).neg
    have A : HasDerivWithinAt Φ (φ' 0) (Ici 0) 0 :=
      h.hasDerivWithinAt.congr (fun _ hu => if_pos hu) (if_pos le_rfl)
    have B : HasDerivWithinAt Φ (φ' 0) (Iic 0) 0 := by
      apply he.hasDerivWithinAt.congr _ (by simp [Φ,φ_zero])
      intro x hx
      rcases (show x ≤ 0 from hx).eq_or_lt with rfl|hl
      · simp [Φ,φ_zero]
      exact if_neg hl.not_ge
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using B.union A)
  · rw [abs_of_pos h₁] at h ⊢
    exact h.congr_of_eventuallyEq ((lt_mem_nhds h₁).mono fun _ hu => if_pos (le_of_lt hu))

theorem Φ_cont (ht : |t| ≤ 1) : ContinuousAt Φ t := (Φ_diff ht).continuousAt

theorem Φ'_cont (ht : |t| ≤ 1) : ContinuousAt Φ' t :=
  (φ'_cont ⟨abs_nonneg t,ht⟩).comp continuousAt_id.abs

theorem Φ_id (ht : |t| ≤ 1) : (1-t^2)*Φ' t - 6*t*Φ t = w |t| - 1/32 := by
  rw [← φ_id ⟨abs_nonneg _,ht⟩,Φ',Φ]
  split_ifs with h
  · rw [abs_of_nonneg h]
  rw [abs_of_neg (lt_of_not_ge h)]
  ring

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Seven
open Intrinsic Angle

def referenceDir : Dir :=
  ⟨EuclideanSpace.single (0:Fin 7) (1:ℝ),by simp⟩

end BoundaryArea.Seven

namespace BoundaryArea.Odd
open Seven Intrinsic Angle

def coord (i : Fin 7) (u : Dir) : ℝ := (u : Space 7) i

theorem norm_dir (u : Dir) : ‖(u:Space 7)‖ = 1 := by
  simp

theorem coord_abs (i : Fin 7) (u : Dir) : |coord i u| ≤ 1 := by
  simpa [norm_dir,coord] using PiLp.norm_apply_le (u:Space 7) i

theorem coord_ref (u : Dir) :
    inner ℝ (u:Space 7) (referenceDir:Space 7) = coord 0 u := by
  simp [referenceDir,EuclideanSpace.inner_single_right,coord]

@[fun_prop] theorem coord_cont (i : Fin 7) : Continuous (coord i) := by
  exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

def ax (i : Fin 6) (t : ℝ) : Space 7 :=
  EuclideanSpace.single i.succ (1:ℝ) + t • (referenceDir:Space 7)

theorem ax_succ (i : Fin 6) (t : ℝ) : ax i t i.succ = 1 := by
  simp [ax,referenceDir,EuclideanSpace.single_apply]

theorem ax_zero (i : Fin 6) (t : ℝ) : ax i t 0 = t := by
  simp [ax,referenceDir,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero i)]

theorem ax_inner (i : Fin 6) (t : ℝ) (x : Space 7) :
    inner ℝ (ax i t) x = x i.succ + t*x 0 := by
  simp [ax,referenceDir,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]

def flip (i : Fin 6) (t : ℝ) (u : Dir) : Dir :=
  ⟨-((Submodule.span ℝ {ax i t}).reflection (u:Space 7)), by
    simp [Dir,UnitDir]⟩

theorem flip_iso (i : Fin 6) (t : ℝ) : Isometry (flip i t) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Subtype.dist_eq,flip]

theorem flip_surj (i : Fin 6) (t : ℝ) : Function.Surjective (flip i t) := by
  intro x
  refine ⟨flip i t x,Subtype.ext ?_⟩
  simp [flip,Submodule.reflection_reflection]

def proj (i : Fin 6) (t : ℝ) (u : Dir) :=
  (coord i.succ u + t*coord 0 u)/(1+t^2)

theorem flip_coord (i : Fin 6) (t : ℝ) (u : Dir) (j : Fin 7) :
    coord j (flip i t u) = coord j u - 2*proj i t u*ax i t j := by
  have h : ‖ax i t‖^2 = 1+t^2 := by
    rw [← real_inner_self_eq_norm_sq,ax_inner,ax_succ,ax_zero,sq]
  simp [coord,flip,Submodule.reflection_singleton_apply,ax_inner,h,proj]
  ring

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

def pc (i : Fin 6) (t : ℝ) (u : Dir) :=
    (coord 0 u*(1+t^2)-(coord i.succ u+t*coord 0 u)*(2*t))/(1+t^2)^2

def Y (i : Fin 6) (t : ℝ) (u : Dir) := coord i.succ (flip i t u)
def Z (i : Fin 6) (t : ℝ) (u : Dir) := coord 0 (flip i t u)

def rot (i : Fin 6) (t : ℝ) (u : Dir) := Y i t u * Φ (Z i t u)
def drot (i : Fin 6) (t : ℝ) (u : Dir) :=
    -2*pc i t u*Φ (Z i t u) +
    Y i t u*(Φ' (Z i t u)*(-2*(pc i t u*t+proj i t u)))

theorem dproj (i : Fin 6) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => proj i x u) (pc i t u) t := by
  have I := hasDerivAt_id' t
  convert ((I.mul_const (coord 0 u)).const_add (coord i.succ u)).div
    ((I.pow 2).const_add 1) (by change 1+t^2 ≠ 0; positivity) using 1
  norm_num [pc]

theorem dY (i : Fin 6) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => Y i x u) (-2*pc i t u) t := by
  simp only [Y,flip_coord,ax_succ,mul_one]
  convert ((dproj i t u).const_mul 2).const_sub (coord i.succ u) using 1
  ring

theorem dZ (i : Fin 6) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => Z i x u) (-2*(pc i t u*t+proj i t u)) t := by
  simp only [Z,flip_coord,ax_zero]
  convert (((dproj i t u).const_mul 2).mul (hasDerivAt_id' t)).const_sub (coord 0 u) using 1
  ring

theorem rot_diff (i : Fin 6) (t : ℝ) (u : Dir) :
    HasDerivAt (fun x => rot i x u) (drot i t u) t := by
  have h := Φ_diff (t:=Z i t u) (coord_abs 0 (flip i t u))
  have e := h.comp t (dZ i t u)
  exact (dY i t u).mul e

theorem rot_zero (i : Fin 6) (u : Dir) :
    drot i 0 u = 2*(coord i.succ u ^ 2*Φ' (coord 0 u) - coord 0 u*Φ (coord 0 u)) := by
  simp [drot,pc,proj,Y,Z,flip_coord,ax_zero,ax_succ]
  ring

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

theorem Y_cont (i : Fin 6) : Continuous (fun p : ℝ × Dir => Y i p.1 p.2) := by
  simp only [Y,flip_coord,ax_succ,proj]
  fun_prop (disch := intros; positivity)

theorem Z_cont (i : Fin 6) : Continuous (fun p : ℝ × Dir => Z i p.1 p.2) := by
  simp only [Z,flip_coord,ax_zero,proj]
  fun_prop (disch := intros; positivity)

theorem rot_cont (i : Fin 6) : Continuous (fun p : ℝ × Dir => rot i p.1 p.2) := by
  apply (Y_cont i).mul
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (Φ_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt

theorem drot_cont (i : Fin 6) : Continuous (fun p : ℝ × Dir => drot i p.1 p.2) := by
  have H : Continuous (fun p : ℝ × Dir => Φ (Z i p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Φ_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt
  have K : Continuous (fun p : ℝ × Dir => Φ' (Z i p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Φ'_cont (coord_abs 0 (flip i p.1 p.2))).comp (f:=fun p : ℝ × Dir => Z i p.1 p.2) (Z_cont i).continuousAt
  have Yc := Y_cont i
  unfold drot pc proj
  fun_prop (disch := intros; positivity)

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

abbrev Ω : Measure Dir := μH[(6:ℝ)]

theorem Ω_finite : IsFiniteMeasure Ω := by
  haveI := dim_seven
  exact sphere_finite (E:=Space 7) (m:=6)

theorem Ω_compact : CompactSpace Dir :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space 7) 1)

theorem Ω_int {f : Dir → ℝ} (hf : Continuous f) : Integrable f Ω := by
  haveI := Ω_finite
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Ω_pres {e : Dir → Dir} (he : Isometry e) (hs : Function.Surjective e) :
    MeasurePreserving e Ω Ω := by
  refine ⟨he.continuous.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply he.continuous.measurable hS]
  simpa [hs.range_eq] using he.hausdorffMeasure_preimage (d:=(6:ℝ)) (.inr hs) S

theorem Ω_inv {e : Dir → Dir} (he : Isometry e) (hs : Function.Surjective e) (f : Dir → ℝ) :
    (∫ u, f (e u) ∂Ω) = ∫ u, f u ∂Ω := by
  exact (Ω_pres he hs).integral_comp he.isClosedEmbedding.measurableEmbedding f

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

theorem rot_int (i : Fin 6) : Integrable (drot i 0) Ω ∧ (∫ u, drot i 0 u ∂Ω) = 0 := by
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


end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

theorem sum_coords (u : Dir) : ∑ i : Fin 6, (coord i.succ u)^2 = 1 - (coord 0 u)^2 := by
  have H := congrArg (fun t : ℝ => t^2) (norm_dir u)
  change ‖(u:Space 7)‖^2 = (1:ℝ)^2 at H
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_succ] at H
  simp only [Real.norm_eq_abs,sq_abs] at H
  unfold coord
  linarith only [H]

theorem sum_rot (u : Dir) :
    ∑ i : Fin 6, drot i 0 u = 2*(w |coord 0 u| - 1/32) := by
  simp only [rot_zero, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_coords,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Φ_id (coord_abs 0 u)]
  ring

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd
open Seven Intrinsic Angle

theorem wang_cont : Continuous (fun u : Dir => w |coord 0 u|) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (dom ⟨abs_nonneg _,coord_abs 0 u⟩).dw.continuousAt.comp
    (f:=fun u => |coord 0 u|) (coord_cont 0).abs.continuousAt

theorem full_norm : (∫ u, (w |coord 0 u| - 1/32) ∂Ω) = 0 := by
  have H : (∫ u, ∑ i : Fin 6, drot i 0 u ∂Ω) = 0 := by
    rw [integral_finset_sum _ (fun i _ => (rot_int i).1)]
    exact Finset.sum_eq_zero (fun i _ => (rot_int i).2)
  simp only [sum_rot, integral_const_mul] at H
  linarith

theorem hemi_norm :
    (∫ u, w |coord 0 u| - 1/32 ∂directions 6 referenceDir) = 0 := by
  haveI := dim_seven
  haveI := Ω_finite
  let f := fun u : Dir => w |coord 0 u| - 1/32
  let k := (facing referenceDir).indicator f
  have hk : Integrable k Ω :=
    ((Ω_int wang_cont).sub (integrable_const _)).indicator (facing_open _).measurableSet
  have hs : Function.Surjective (antipode (E:=Space 7)) :=
    fun u => ⟨antipode u,Subtype.ext (neg_neg (u:Space 7))⟩
  have hne : ∀ᵐ u ∂Ω, coord 0 u ≠ 0 := by
    rw [ae_iff]
    have H := equator_zero (m:=6) referenceDir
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
    (∫ u, 64 * w (inner ℝ (u:Space 7) (referenceDir:Space 7))
      ∂directions 6 referenceDir) = 2 * (directions 6 referenceDir).real univ := by
  haveI := dim_seven
  haveI := dir_finite (m:=6) referenceDir
  have h := hemi_norm
  have hw : Integrable (fun u => w |coord 0 u|) (directions 6 referenceDir) := (Ω_int wang_cont).restrict
  rw [integral_sub hw (integrable_const (1/32:ℝ)),
    integral_const,smul_eq_mul] at h
  have e : (fun u : Dir => w (inner ℝ (u:Space 7) (referenceDir:Space 7))) =ᵐ[
      directions 6 referenceDir] fun u => w |coord 0 u| := by
    filter_upwards [ae_restrict_mem (μ:=Ω) (facing_open referenceDir).measurableSet] with u hu
    change 0 < inner ℝ (u:Space 7) (referenceDir:Space 7) at hu
    rw [coord_ref] at hu ⊢
    rw [abs_of_pos hu]
  rw [integral_const_mul,integral_congr_ae e]
  linarith

end BoundaryArea.Odd
end
