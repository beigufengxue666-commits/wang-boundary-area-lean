import Eight.FlatError

/-! 边界反射。只对检验函数反射，反射后的度量不需要光滑。 -/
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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

open Fermi
local notation "H" => height8.h

def unitSlope (g : E → Form E) (z : E) := (H (up g H z))⁻¹ • up g H z

theorem slope_height (hg : Positive (g z)) : H (unitSlope g z) = 1 := by
  rw [unitSlope,map_smul,smul_eq_mul,inv_mul_cancel₀ (up_pos hg height8.nonzero).ne']

theorem slope_pair (hg : Positive (g z)) (v : E) :
    g z (unitSlope g z) v = (H (up g H z))⁻¹ * H v := by
  rw [unitSlope,map_smul,ContinuousLinearMap.smul_apply,up_eq hg,smul_eq_mul]

theorem slope_normal (hg : Positive (g z)) :
    H (inward g H z) • unitSlope g z = inward g H z := by
  have hp := span_pos hg height8.nonzero
  have hq : H (up g H z) = spanNorm g H z ^2 := (Real.sq_sqrt (up_pos hg height8.nonzero).le).symm
  rw [inward_height hg height8.nonzero, unitSlope,smul_smul,hq]
  unfold inward
  congr 1
  field_simp

theorem slope_reg (hg : Positive (g z)) (hs : ContDiffAt ℝ 3 g z) :
    ContDiffAt ℝ 3 (unitSlope g) z := by
  obtain ⟨e,he⟩ := hg.equiv
  have hi : ContDiffAt ℝ 3 ContinuousLinearMap.inverse (g z) := by
    rw [he]; exact contDiffAt_map_inverse e
  have hu : ContDiffAt ℝ 3 (up g H) z := (hi.comp z hs).clm_apply contDiffAt_const
  have hv := height8.h.contDiff.contDiffAt.comp z hu
  exact (hv.inv (up_pos hg height8.nonzero).ne').smul hu

def reflect (n : E → E) (x : E) := x - (2*H x) • n x

theorem reflect_reg {n : E → E} (h : ContDiffAt ℝ 3 n z) :
    ContDiffAt ℝ 3 (reflect n) z :=
  contDiffAt_id.sub ((contDiffAt_const.mul height8.h.contDiff.contDiffAt).smul h)

theorem reflect_height {n : E → E} (h : H (n z) = 1) :
    H (reflect n z) = -H z := by
  rw [reflect,map_sub,map_smul,smul_eq_mul,h]; ring

theorem reflect_deriv {n : E → E} (hn : DifferentiableAt ℝ n z)
    (hk : H z = 0 ∨ fderiv ℝ n z = 0) (v : E) :
    fderiv ℝ (reflect n) z v = v - (2*H v) • n z := by
  have h := (hasFDerivAt_id z).sub
    ((height8.h.hasFDerivAt.const_mul 2).fun_smul hn.hasFDerivAt)
  change fderiv ℝ (id - fun x => (2*H x) • n x) z v = _
  rw [h.fderiv]
  rcases hk with hk|hk <;> simp [hk]

theorem reflect_isometry (hg : Positive (g z)) (v w : E) :
    g z (v - (2*H v) • unitSlope g z) (w - (2*H w) • unitSlope g z) = g z v w := by
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,slope_pair hg,slope_height hg]
  rw [hg.symm v (unitSlope g z),slope_pair hg]
  ring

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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

open Fermi
local notation "H" => height8.h

def Mirror (g : E → Form E) (R : E → E) (z : E) : Prop :=
  ContDiffAt ℝ 3 R z ∧ H (R z) = -H z ∧
    (H z = 0 → R z = z ∧ fderiv ℝ R z (inward g H z) = -inward g H z)

theorem mirror_here (hg : Positive (g z)) (hs : ContDiffAt ℝ 3 g z) :
    Mirror g (reflect (unitSlope g)) z := by
  have hr := slope_reg hg hs
  refine ⟨reflect_reg hr,reflect_height (slope_height hg),fun hz => ⟨?_,?_⟩⟩
  · simp [reflect,hz]
  rw [reflect_deriv (hr.differentiableAt (by norm_num)) (Or.inl hz),
    mul_smul,slope_normal hg,two_smul]; abel

theorem make_mirror (hg : MetricAt g z) (hs : ContDiffAt ℝ 3 g z) :
    ∃ R : E → E, (∀ᶠ t in 𝓝 z, Mirror g R t) ∧
      ∀ v w, g z (fderiv ℝ R z v) (fderiv ℝ R z w) = g z v w := by
  by_cases hz : H z = 0
  · refine ⟨reflect (unitSlope g),?_,?_⟩
    · filter_upwards [hg.positive,hs.eventually (by simp)] with t hp ht
      exact mirror_here hp ht
    intro v w
    have hd := (slope_reg hg.pos hs).differentiableAt (by norm_num)
    rw [reflect_deriv hd (Or.inl hz),reflect_deriv hd (Or.inl hz)]
    exact reflect_isometry hg.pos v w
  let n := fun _ : E => unitSlope g z
  refine ⟨reflect n,?_,?_⟩
  · filter_upwards [height8.h.continuous.continuousAt.eventually_ne hz] with t ht
    exact ⟨reflect_reg contDiffAt_const, reflect_height (slope_height hg.pos), fun h => (ht h).elim⟩
  intro v w
  have hd : DifferentiableAt ℝ n z := differentiableAt_const _
  have hh : H z = 0 ∨ fderiv ℝ n z = 0 := Or.inr (by simp [n])
  rw [reflect_deriv hd hh,reflect_deriv hd hh]
  exact reflect_isometry hg.pos v w

theorem pair_normalized (hg : MetricAt g z) (hs : ContDiffAt ℝ 3 g z)
    (L : E ≃L[ℝ] E) (hl : ∀ v w, g z (L v) (L w) = inner ℝ v w) :
    ∃ R : E → E, (∀ᶠ t in 𝓝 z, Mirror g R t) ∧
      Normalized g L.symm z ∧ Normalized g (L.symm ∘ R) z := by
  obtain ⟨R,hR,hr⟩ := make_mirror hg hs
  have hv (v w : E) : inner ℝ (L.symm v) (L.symm w) = g z v w := by
    rw [← hl,L.apply_symm_apply,L.apply_symm_apply]
  refine ⟨R,hR,?_,?_⟩
  · intro v w
    rw [L.symm.hasFDerivAt.fderiv]; exact hv v w
  intro v w
  have hd := hR.self_of_nhds.1.differentiableAt (by norm_num)
  rw [(L.symm.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  exact (hv _ _).trans (hr v w)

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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

open Fermi
local notation "H" => height8.h

variable {R : E → E}

def Cut (g : E → Form E) (a : E → ℝ) (t : E) : Prop :=
  ContDiffAt ℝ 3 a t ∧ (H t = 0 → fderiv ℝ a t (inward g H t) = 0)

theorem wall_cut (h : Mirror g R z) (ha : ContDiffAt ℝ 3 a z) (hb : ContDiffAt ℝ 3 a (R z)) :
    Cut g (fun x => a x * a (R x)) z := by
  have hd := hb.comp z h.1
  refine ⟨ha.mul hd,fun hz => ?_⟩
  obtain ⟨he,hd'⟩ := h.2.2 hz
  have h₁ := (ha.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := (hb.differentiableAt (by norm_num)).hasFDerivAt.comp z
    (h.1.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (fun x => a x * (a ∘ R) x) z _ = _
  rw [(h₁.fun_mul h₂).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,hd',Function.comp_apply,he,map_neg]
  ring

theorem get_cut {V : Set E} (hv : V ∈ 𝓝 z) (hr : ∀ᶠ t in 𝓝 z, Mirror g R t) :
    ∃ a : E → ℝ, HasCompactSupport a ∧ tsupport a ⊆ V ∧
      (∀ t, |a t| ≤ 1) ∧ (∀ᶠ t in 𝓝 z, a t = 1) ∧ ∀ t ∈ tsupport a, Cut g a t := by
  have hh : ∀ᶠ t in 𝓝 z, H t = 0 → H z = 0 := by
    by_cases hz : H z = 0
    · exact Eventually.of_forall fun _ _ => hz
    filter_upwards [height8.h.continuous.continuousAt.eventually_ne hz] with t ht
    exact fun h => (ht h).elim
  obtain ⟨r,rp,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hv (show {t | Mirror g R t ∧ (H t = 0 → H z = 0)} ∈ 𝓝 z from hr.and hh))
  let b : ContDiffBump z := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have h' : tsupport b ⊆ V ∩ {t | Mirror g R t ∧ (H t = 0 → H z = 0)} :=
    b.tsupport_eq.symm ▸ hs
  have hb (x : E) : ContDiffAt ℝ 3 b x := by
    simpa using (b.contDiff (n:=3)).contDiffAt (x:=x)
  by_cases hz : H z = 0
  · have he : Tendsto R (𝓝 z) (𝓝 z) := by
      have he := hr.self_of_nhds.1.continuousAt.tendsto
      rwa [(hr.self_of_nhds.2.2 hz).1] at he
    refine ⟨fun t => b t * b (R t),b.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans (h'.trans inter_subset_left),fun t => ?_,?_,?_⟩
    · rw [abs_of_nonneg (mul_nonneg b.nonneg b.nonneg)]
      exact mul_le_one₀ b.le_one b.nonneg b.le_one
    · filter_upwards [b.eventuallyEq_one,b.eventuallyEq_one.comp_tendsto he] with t ht ht'
      change b t = 1 at ht
      change b (R t) = 1 at ht'
      rw [ht,ht',one_mul]
    intro t ht
    exact wall_cut (h' (tsupport_mul_subset_left ht)).2.1 (hb _) (hb _)
  refine ⟨b,b.hasCompactSupport,h'.trans inter_subset_left,fun t => ?_,b.eventuallyEq_one,?_⟩
  · rw [abs_of_nonneg b.nonneg]; exact b.le_one
  exact fun t ht => ⟨hb t,fun h => (hz ((h' ht).2.2 h)).elim⟩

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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

open Fermi
local notation "H" => height8.h

variable {R : E → E}

def twins (a : E → ℝ) (D R : E → E) (f : E → ℝ) (z : E) :=
  probe a D f z + probe a (D ∘ R) f z

theorem twins_cut (h : Mirror g R z) (ha : Cut g a z) (L : E ≃L[ℝ] E) (hf : Test f) :
    Cut g (twins a L R f) z := by
  let q := f ∘ L
  have hq (t : E) : ContDiffAt ℝ 3 q t :=
    (hf.sm.contDiffAt.of_le ENat.LEInfty.out).comp t L.contDiff.contDiffAt
  have hb := (hq (R z)).comp z h.1
  refine ⟨(ha.1.mul (hq z)).add (ha.1.mul hb),fun hz => ?_⟩
  obtain ⟨he,hd⟩ := h.2.2 hz
  have h₁ := (ha.1.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := ((hq z).differentiableAt (by norm_num)).hasFDerivAt
  have h₃ := ((hq (R z)).differentiableAt (by norm_num)).hasFDerivAt.comp z
    (h.1.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (fun x => a x * q x + a x * (q ∘ R) x) z _ = _
  rw [((h₁.fun_mul h₂).fun_add (h₁.fun_mul h₃)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,hd,Function.comp_apply,he,map_neg,ha.2 hz]
  ring

theorem ell_add {b : E → ℝ} (hg : MetricAt g z) (ha : ContDiffAt ℝ 3 a z)
    (hb : ContDiffAt ℝ 3 b z) : ell g (fun t => a t+b t) z = ell g a z + ell g b z := by
  have he : grad g (fun t => a t+b t) =ᶠ[𝓝 z] fun t => grad g a t + grad g b t := by
    filter_upwards [ha.eventually (by simp),hb.eventually (by simp)] with t h k
    unfold grad
    rw [((h.differentiableAt (by norm_num)).hasFDerivAt.fun_add
      (k.differentiableAt (by norm_num)).hasFDerivAt).fderiv,map_add]
  exact (div_congr he).trans (div_add
    ((grad_regular hg ha).differentiableAt (by norm_num))
    ((grad_regular hg hb).differentiableAt (by norm_num)))

theorem twins_error {η s : ℝ} (he : 0 < η) (hs : 0 < s)
    (hk : HasCompactSupport a) (ha : ∀ z ∈ tsupport a, Cut g a z)
    (h₁ : ∀ z ∈ tsupport a, Main g B η z)
    (h₂ : ∀ z ∈ tsupport a, Main g (B ∘ R) η z) :
    ∀ᶠ L in atTop, ∀ z ∈ tsupport a, ∀ f, Test f →
      |L*twins a B R f z - ell g (twins a B R f) z -
        a z*(P coord.e L f (B z) + P coord.e L f (B (R z)))| ≤
      η*(|a z|+s)*(rad coord.e L f (B z)+rad coord.e L f (B (R z))) := by
  filter_upwards [uniform_error he hs hk.isCompact (fun t ht => (ha t ht).1) h₁,
    uniform_error he hs hk.isCompact (fun t ht => (ha t ht).1) h₂] with L hu hv z hz f hf
  have hg := (h₁ z hz).1
  have hb := (h₁ z hz).2.1
  have hd := (h₂ z hz).2.1
  have hc := (ha z hz).1
  have h₃ := error_eq hg hb hf hc L
  have h₄ := error_eq hg hd hf hc L
  have heq : L*twins a B R f z - ell g (twins a B R f) z -
      a z*(P coord.e L f (B z) + P coord.e L f (B (R z))) =
      -(err g a B f z + err g a (B ∘ R) f z) := by
    unfold twins
    rw [ell_add hg (probe_regular hc hb hf) (probe_regular hc hd hf)]
    rw [Function.comp_apply] at h₄
    linarith only [h₃,h₄]
  rw [heq,abs_neg,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hu z hz f) (hv z hz f))

end BoundaryArea.Flat
end
