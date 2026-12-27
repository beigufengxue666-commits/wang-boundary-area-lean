import Eight.Neumann
import Eight.HalfDiv
import Eight.Volume
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! 常系数算子在欧氏空间上的稠密值域。用卷积与二次屏障证明，无需假定弱解已有弱导数。 -/
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

theorem d2_nonpos {f g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (h : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! hp
  have hz := hm.hasDerivAt_eq_zero (hd 0)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
    filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
      self_mem_nhdsWithin] with t ht hpos
    simp only [zero_add,hz,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt hpos))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhdsWithin_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hm
  let t := min b r / 2
  have ht : 0 < t := by unfold t; positivity
  have hs : t < min b r := by unfold t; linarith [lt_min hb hr]
  have hu := hr' (show t ∈ ball (0:ℝ) r by
    rw [mem_ball, Real.dist_eq, sub_zero,abs_of_pos ht]; exact (lt_min_iff.mp hs).2)
  obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_slope f g ht
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn (fun x _ => hd x)
  have hl : 0 < g z := hb' ⟨by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hz'.1]
    exact hz'.2.trans (lt_min_iff.mp hs).1, hz'.1⟩
  exact (not_le.mpr hl) (he.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hu) (sub_nonneg.mpr ht.le)))

theorem bound_at_max {f : E → ℝ} {x v : E} {g : E → ℝ} {a b : ℝ}
    (hm : IsLocalMax (fun y => f y - b*‖y‖^2) x)
    (h : ∀ z, HasLineDerivAt ℝ f (g z) z v)
    (k : HasLineDerivAt ℝ g a x v) : a ≤ b * (2 * ‖v‖^2) := by
  let l := fun t : ℝ => x+t • v
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hm' : IsLocalMax (fun t => f (l t) - b*‖l t‖^2) 0 := by
    have hx : l 0 = x := by simp [l]
    have h₀ : IsLocalMax (fun y => f y - b*‖y‖^2) (l 0) := hx.symm ▸ hm
    exact (dl 0).continuousAt.eventually h₀
  apply sub_nonpos.mp
  apply d2_nonpos (g:=fun t => g (l t) - b * (2 * inner ℝ (l t) v)) hm'
  · intro t
    have ht : HasDerivAt (fun s => f (l s)) (g (l t)) t := by
      have hj : HasDerivAt (fun s => f (l t+s • v)) (g (l t)) (t-t) := by
        rw [sub_self]; exact h _
      simpa [l,Function.comp_def,add_assoc,← add_smul,add_sub_cancel] using
        hj.comp (h := fun x => x-t) t ((hasDerivAt_id' t).sub_const t)
    exact ht.sub (((dl t).norm_sq).const_mul b)
  have hv := (dl 0).inner ℝ (hasDerivAt_const (0:ℝ) v)
  simpa [real_inner_self_eq_norm_sq] using (show HasDerivAt (fun t => g (l t)) a 0 from k).sub
    ((hv.const_mul 2).const_mul b)

end BoundaryArea.Flat
end
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

theorem max_bound {f : E → ℝ} {W : J → E} {g A : J → E → ℝ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous f) {U : ℝ} (hu : ∀ x, f x ≤ U)
    (hg : ∀ i x, HasLineDerivAt ℝ f (g i x) x (W i))
    (ha : ∀ i x, HasLineDerivAt ℝ (g i) (A i x) x (W i))
    (he : ∀ x, L * f x = ∑ i, A i x) : f 0 ≤ 0 := by
  by_contra! hf
  let C := ∑ i, 2 * ‖W i‖^2
  have cp : 0 < C+1 := by unfold C; positivity
  let b := L * f 0 / (C+1)
  have bp : 0 < b := div_pos (mul_pos hL hf) cp
  have eb : b*(C+1) = L*f 0 := div_mul_cancel₀ _ cp.ne'
  let R := Real.sqrt (U/b) + 1
  have hr : 0 < R := by unfold R; positivity
  let q := fun y => f y - b*‖y‖^2
  have h₀ : (0:E) ∈ closedBall (0:E) R := mem_closedBall_self hr.le
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn ⟨_,h₀⟩
    (f:=q) (by unfold q; fun_prop)
  have e₀ : f 0 ≤ q x := by simpa [q] using hm h₀
  have hxi : x ∈ ball (0:E) R := by
    rw [mem_ball,dist_zero_right]
    have hx' : ‖x‖^2 ≤ U/b := (le_div_iff₀ bp).mpr (by unfold q at e₀; nlinarith [hu x])
    have hx'' := Real.sqrt_le_sqrt hx'
    rw [Real.sqrt_sq (norm_nonneg _)] at hx''
    unfold R; linarith
  have hx' : IsLocalMax q x := by
    filter_upwards [closedBall_mem_nhds_of_mem hxi] with y hy using hm hy
  have h₁ : L*f x ≤ b*C := by
    rw [he,show b*C = ∑ i, b*(2*‖W i‖^2) from Finset.mul_sum ..]
    exact Finset.sum_le_sum fun i _ => bound_at_max hx' (hg i) (ha i x)
  have h₂ : f 0 ≤ f x := e₀.trans (sub_le_self _ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left h₂ hL.le]

theorem max_zero {f : E → ℝ} {W : J → E} {g A : J → E → ℝ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    (hg : ∀ i x, HasLineDerivAt ℝ f (g i x) x (W i))
    (ha : ∀ i x, HasLineDerivAt ℝ (g i) (A i x) x (W i))
    (he : ∀ x, L * f x = ∑ i, A i x) : f 0 = 0 := by
  apply le_antisymm (max_bound hL hc (fun x => (le_abs_self _).trans (hu x)) hg ha he)
  apply neg_nonpos.mp
  exact max_bound (W:=W) (g:=fun i x => -g i x) (A:=fun i x => -A i x) hL hc.neg
    (fun x => (neg_le_abs _).trans (hu x)) (fun i x => (hg i x).neg)
    (fun i x => (ha i x).neg) (fun x => by simp [he])

end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

def D (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

structure Test (f : E → ℝ) : Prop where
  sm : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

variable {f g : E → ℝ}

theorem Test.mp (h : Test f) : MemLp f 2 volume :=
  h.sm.continuous.memLp_of_hasCompactSupport h.supp

theorem Test.int (h : Test f) : Integrable f volume :=
  h.sm.continuous.integrable_of_hasCompactSupport h.supp

theorem Test.diff (h : Test f) (x : E) : DifferentiableAt ℝ f x :=
  (h.sm.differentiable (by simp)) x

theorem Test.dir (h : Test f) (v : E) : Test (D v f) :=
  ⟨(contDiff_infty_iff_fderiv.mp h.sm).2.clm_apply contDiff_const,
    (h.supp.fderiv ℝ).comp_left (g:=fun A : E →L[ℝ] ℝ => A v) rfl⟩

theorem Test.mix (h : Test f) (v w x : E) :
    D v (D w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have ha := ((contDiff_infty_iff_fderiv.mp h.sm).2.differentiable (by simp) x).hasFDerivAt
  unfold D
  rw [(ha.clm_apply (hasFDerivAt_const w x)).fderiv]
  simp

theorem Test.swap (h : Test f) (v w x : E) :
    D v (D w f) x = D w (D v f) x := by
  rw [h.mix,h.mix]
  exact (h.sm.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out) v w

theorem Test.prod (h : Test f) (k : Test g) : Test (fun x => f x*g x) :=
  ⟨h.sm.mul k.sm, h.supp.mul_right⟩

theorem Test.scale (h : Test f) (a : ℝ) : Test (fun x => a*f x) :=
  ⟨contDiff_const.mul h.sm,h.supp.comp_left (g:=fun x => a*x) (mul_zero a)⟩

theorem Test.plus (h : Test f) (k : Test g) : Test (fun x => f x + g x) :=
  ⟨h.sm.add k.sm,h.supp.add k.supp⟩

theorem Test.minus (h : Test f) (k : Test g) : Test (fun x => f x - g x) :=
  ⟨h.sm.sub k.sm,h.supp.sub k.supp⟩

theorem test_zero : Test (fun _ => 0) :=
  ⟨contDiff_const,HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)⟩

theorem test_sum {ι : Type*} {u : ι → E → ℝ} (s : Finset ι) (hu : ∀ i, Test (u i)) :
    Test (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using test_zero
  | @insert i s hi h => simpa only [Finset.sum_insert hi] using (hu i).plus h

def P (W : J → E) (L : ℝ) (f : E → ℝ) (x : E) := L*f x - ∑ i, D (W i) (D (W i) f) x

theorem Test.op (h : Test f) (W : J → E) (L : ℝ) : Test (P W L f) :=
  (h.scale L).minus (test_sum _ fun i => (h.dir (W i)).dir (W i))

end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

variable {f g : E → ℝ}

theorem Test.trans (h : Test f) (x : E) : Test (fun z => f (x-z)) :=
  ⟨h.sm.comp (contDiff_const.sub contDiff_id),
    h.supp.comp_homeomorph (Homeomorph.subLeft x)⟩

theorem Test.trans_D (h : Test f) (x v : E) :
    D v (fun z => f (x-z)) = fun z => -D v f (x-z) := by
  funext z
  have ha := (h.diff (x-z)).hasFDerivAt.comp (f:=fun t => x-t) z
    ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
  change fderiv ℝ (f ∘ (fun t => x-t)) z v = _
  rw [ha.fderiv]
  simp [D]

theorem Test.trans_P (h : Test f) (x : E) (W : J → E) (L : ℝ) :
    P W L (fun z => f (x-z)) = fun z => P W L f (x-z) := by
  funext z
  unfold P
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h.trans_D]
  let q := fun z => D (W i) f (x-z)
  have hk := ((((h.dir (W i)).trans x).diff z).hasFDerivAt.neg).fderiv
  rw [show D (W i) (fun z => -D (W i) f (x-z)) z = -D (W i) q z by
    change fderiv ℝ (-q) z (W i) = _; rw [hk]; rfl]
  unfold q
  rw [(h.dir (W i)).trans_D, neg_neg]

def moll (u : Sq (volume : Measure E)) (f : E → ℝ) (x : E) :=
  ∫ t, u t * f (x-t)

theorem Test.moll_diff (h : Test f) (u : Sq (volume : Measure E)) (x : E) :
    DifferentiableAt ℝ (moll u f) x ∧ ∀ v : E,
    HasLineDerivAt ℝ (moll u f) (moll u (D v f) x) x v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi := (Lp.memLp u).locallyIntegrable (by norm_num)
  have ha := h.supp.hasFDerivAt_convolution_right L hi (h.sm.of_le (by simp)) x
  refine ⟨ha.differentiableAt,fun v => ?_⟩
  have he := (h.supp.fderiv ℝ).convolutionExists_right (L.precompR E)
    hi (contDiff_infty_iff_fderiv.mp h.sm).2.continuous x
  have hb := ha.hasLineDerivAt v
  unfold convolution at hb
  rw [ContinuousLinearMap.integral_apply he] at hb
  exact hb

theorem Test.moll_bound (h : Test f) (u : Sq (volume : Measure E)) :
    ∃ C : ℝ, ∀ x, |moll u f x| ≤ C := by
  refine ⟨‖u‖*‖h.mp.toLp f‖,fun x => ?_⟩
  let m := (h.trans x).mp
  have he : ‖m.toLp _‖ = ‖h.mp.toLp _‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Neumann.energy,Neumann.energy]
    exact integral_sub_left_eq_self (fun t => f t ^ 2) volume x
  rw [← he]
  have he' : moll u f x = inner ℝ u (m.toLp _) := by
    rw [pair]
    exact integral_congr_ae (m.coeFn_toLp.mono fun t ht => by simp only [ht])
  rw [he']
  exact abs_real_inner_le_norm ..
end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

variable {f g : E → ℝ}

theorem Test.D_add (h : Test f) (k : Test g) (v : E) :
    D v (fun t => f t + g t) = fun t => D v f t + D v g t := by
  funext x
  change fderiv ℝ (f + g) x v = _
  rw [((h.diff x).hasFDerivAt.add (k.diff x).hasFDerivAt).fderiv]
  rfl

theorem Test.D_scale (h : Test f) (c : ℝ) (v : E) :
    D v (fun t => c * f t) = fun t => c * D v f t := by
  funext x
  change fderiv ℝ (fun t => c * f t) x v = _
  rw [((h.diff x).hasFDerivAt.const_mul c).fderiv]
  rfl

theorem Test.P_add (h : Test f) (k : Test g) (W : J → E) (L : ℝ) (x : E) :
    P W L (fun t => f t + g t) x = P W L f x + P W L g x := by
  simp only [P,h.D_add k,Test.D_add (h.dir _) (k.dir _),Finset.sum_add_distrib]
  ring

theorem Test.P_scale (h : Test f) (c : ℝ) (W : J → E) (L : ℝ) (x : E) :
    P W L (fun t => c * f t) x = c * P W L f x := by
  simp only [P,h.D_scale,Test.D_scale (h.dir _),← Finset.mul_sum]
  ring

def image (W : J → E) (L : ℝ) : Submodule ℝ (Sq (volume : Measure E)) where
  carrier := {u | ∃ f, Test f ∧ u =ᵐ[volume] P W L f}
  zero_mem' := by
    refine ⟨_,test_zero,?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
    have hz (v : E) : D v (fun _ => 0) = fun _ => 0 := by funext t; simp [D]
    simp [P,hz]
  add_mem' := by
    rintro u v ⟨f,h,hf⟩ ⟨g,k,hg⟩
    refine ⟨_,h.plus k,?_⟩
    filter_upwards [Lp.coeFn_add u v,hf,hg] with x hx h₁ h₂
    rw [hx,Pi.add_apply,h₁,h₂,h.P_add k]
  smul_mem' := by
    rintro c u ⟨f,h,hf⟩
    refine ⟨_,h.scale c,?_⟩
    filter_upwards [Lp.coeFn_smul c u,hf] with x hx h₁
    rw [hx,Pi.smul_apply,smul_eq_mul,h₁,h.P_scale]

end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

variable {W : J → E} {L : ℝ} {u : Sq (volume : Measure E)}

theorem ann_eqn (hu : u ∈ (image W L)ᗮ) {f : E → ℝ} (h : Test f) (x : E) :
    L*moll u f x = ∑ i, moll u (D (W i) (D (W i) f)) x := by
  have hl := ((h.trans x).op W L).mp
  let z := hl.toLp _
  have hz : z ∈ image W L := ⟨_,h.trans x,hl.coeFn_toLp⟩
  have he : (∫ t, u t * P W L f (x-t)) = 0 := by
    refine Eq.trans ?_ (show inner ℝ u z = 0 from
      ((image W L).mem_orthogonal' _).mp hu z hz)
    rw [pair]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with t ht
    rw [show z t = _ from ht,h.trans_P]
  let G := fun i t => u t * D (W i) (D (W i) f) (x-t)
  have hg (i : J) : Integrable (G i) volume :=
    (Lp.memLp u).integrable_mul (((h.dir _).dir _).trans x).mp
  have hf : Integrable (fun t => u t*f (x-t)) volume :=
    (Lp.memLp u).integrable_mul (h.trans x).mp
  have h' : (∫ t, L * (u t * f (x-t)) - ∑ i, G i t) = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) he
    simp only [P,G,← Finset.mul_sum]
    ring
  rw [integral_sub (hf.const_mul L) (integrable_finset_sum _ (fun i _ => hg i)),
    integral_const_mul,integral_finset_sum _ (fun i _ => hg i)] at h'
  exact sub_eq_zero.mp h'

theorem ann_zero (hL : 0 < L) (hu : u ∈ (image W L)ᗮ) : u = 0 := by
  have h₁ {f : E → ℝ} (h : Test f) : moll u f 0 = 0 := by
    obtain ⟨C,hC⟩ := h.moll_bound u
    exact max_zero (W:=W) (g:=fun i => moll u (D (W i) f))
      (A:=fun i => moll u (D (W i) (D (W i) f))) hL
      (continuous_iff_continuousAt.mpr fun x => (h.moll_diff u x).1.continuousAt)
      hC (fun i x => (h.moll_diff u x).2 (W i))
      (fun i x => ((h.dir (W i)).moll_diff u x).2 (W i)) (ann_eqn hu h)
  have h₂ : ∀ᵐ x ∂volume, u x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp u).locallyIntegrable (by norm_num))
    intro f hf hs
    have h := h₁ ((show Test f from ⟨hf,hs⟩).trans 0)
    simpa [moll,smul_eq_mul,mul_comm] using h
  apply Lp.ext
  filter_upwards [h₂,Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx he
  exact hx.trans he.symm

theorem dense (W : J → E) (hL : 0 < L) (u : Sq (volume : Measure E)) :
    u ∈ closure (image W L : Set (Sq (volume : Measure E))) := by
  apply Neumann.close
  intro z hz
  rw [ann_zero hL hz,inner_zero_left]

end BoundaryArea.Flat
end
