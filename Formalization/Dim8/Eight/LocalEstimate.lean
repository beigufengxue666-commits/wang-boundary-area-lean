import Eight.FlatEnergy

/-! 局部化误差、双支检验、稠密性与紧性。主项的误差只乘截断后的函数，低阶项可由增大参数控制。 -/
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

theorem young_err {y u z b d e c r a s : ℝ} (hb : b = y*u)
    (h : |z - u*(b-d-e)| ≤ a * (|u|+s)*(c+r)) :
    b^2 ≤ 2*(y*z) + 4*(d^2+e^2) + 6*a^2*(c^2+r^2) + s^2*y^2 := by
  have he : b^2 ≤ y*z + b*d + b*e + (|b|+s*|y|)*(a*c+a*r) := by
    have h₁ := le_abs_self (-(y*(z-u*(b-d-e))))
    rw [abs_neg,abs_mul] at h₁
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    have h₂ : |b| = |y| * |u| := by rw [hb,abs_mul]
    rw [h₂]
    rw [hb] at h₃ ⊢
    linarith only [h₃]
  have G (x t : ℝ) : x*t ≤ x^2/8 + 2*t^2 := by nlinarith [sq_nonneg (x-4*t)]
  have F (x t : ℝ) : x*t ≤ x^2/4 + t^2 := by nlinarith [sq_nonneg (x-2*t)]
  have H (t : ℝ) : (|b|+s*|y|)*(a*t) ≤ b^2/8 + 3*a^2*t^2 + s^2*y^2/4 := by
    have h₁ := G |b| (a*t)
    have h₂ := F (s*|y|) (a*t)
    rw [sq_abs] at h₁
    rw [mul_pow,sq_abs] at h₂
    linarith only [h₁,h₂]
  linarith only [he,G b d,G b e,H c,H r]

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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

def sq (μ : Measure X) (f : X → ℝ) := ∫ x, f x ^ 2 ∂μ

theorem sq_nonneg' (μ : Measure X) (f : X → ℝ) : 0 ≤ sq μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem sq_lp {f : X → ℝ} (hf : MemLp f 2 μ) : sq μ f = ‖hf.toLp _‖^2 :=
  (Neumann.energy f hf).symm

theorem sq_lp' (w : Sq μ) : sq μ w = ‖w‖^2 := by
  rw [sq_lp (Lp.memLp w),Lp.toLp_coeFn]

theorem sq_congr {f g : X → ℝ} (h : f =ᵐ[μ] g) : sq μ f = sq μ g :=
  integral_congr_ae (h.mono fun _ he => by simp only [he])

def Pull (μ : Measure X) (F : X → E) (R : ℝ) : Prop :=
  ∀ v : E → ℝ, MemLp v 2 volume →
    MemLp (v ∘ F) 2 μ ∧ sq μ (v ∘ F) ≤ R*sq volume v

def Lift (μ : Measure X) (F G : X → E) (R : ℝ) : Prop :=
  ∀ b : X → ℝ, MemLp b 2 μ → ∃ t : E → ℝ, MemLp t 2 volume ∧
    t ∘ F =ᵐ[μ] b ∧ (∀ᵐ x ∂μ, t (G x) = 0) ∧ sq volume t ≤ R*sq μ b

def rad (W : J → E) (L : ℝ) (f : E → ℝ) (x : E) := Real.sqrt (Jet W L f x)

def tol (R : ℝ) := (8*R)⁻¹

def Probes (μ : Measure X) (F G : X → E) (W : J → E) (R L s : ℝ) (u y : X → ℝ) : Prop :=
  ∀ f, Test f → ∃ z : X → ℝ, Integrable (fun x => y x*z x) μ ∧
    (∫ x, y x*z x ∂μ) = 0 ∧ ∀ᵐ x ∂μ,
    |z x - u x*(P W L f (F x)+P W L f (G x))| ≤
      tol R * (|u x|+s)*(rad W L f (F x)+rad W L f (G x))

theorem rad_sq {f : E → ℝ} (h : Test f) (W : J → E) (hL : 0 ≤ L) :
    MemLp (rad W L f) 2 volume ∧ sq volume (rad W L f) = sq volume (P W L f) := by
  have he : (fun x => (rad W L f x)^2) = Jet W L f :=
    funext fun x => Real.sq_sqrt (jet_nonneg hL _ _ _)
  refine ⟨(memLp_two_iff_integrable_sq
    (h.jet W L).sm.continuous.sqrt.aestronglyMeasurable).mpr ?_,?_⟩
  · change Integrable (fun x => (rad W L f x)^2) volume; rw [he]; exact (h.jet W L).int
  rw [sq,he,h.energy_formula,q,dot,sq]
  simp only [pow_two]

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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

theorem integrate_error {b d e c r z : X → ℝ} {a : ℝ}
    (hb : MemLp b 2 μ) (hy : MemLp y 2 μ) (hd : MemLp d 2 μ)
    (he : MemLp e 2 μ) (hc : MemLp c 2 μ) (hr : MemLp r 2 μ)
    (hz : Integrable (fun x => y x*z x) μ) (hzero : (∫ x, y x*z x ∂μ) = 0)
    (hm : ∀ᵐ x ∂μ, b x^2 ≤ 2*(y x*z x) + 4*(d x^2+e x^2) +
      6*a^2*(c x^2+r x^2) + s^2*y x^2) :
    sq μ b ≤ 4*(sq μ d + sq μ e) + 6*a^2*(sq μ c + sq μ r) + s^2*sq μ y := by
  have h₁ := (hd.integrable_sq.add he.integrable_sq).const_mul (4:ℝ)
  have h₂ := (hc.integrable_sq.add hr.integrable_sq).const_mul (6*a^2)
  have h₃ := (hz.const_mul (2:ℝ)).add h₁
  have h₄ := hy.integrable_sq.const_mul (s^2)
  have H := integral_mono_ae hb.integrable_sq ((h₃.add h₂).add h₄) hm
  erw [integral_add (h₃.add h₂) h₄,integral_add h₃ h₂,integral_add (hz.const_mul _) h₁,
    integral_const_mul,hzero,mul_zero,zero_add,integral_const_mul,
    integral_add hd.integrable_sq he.integrable_sq,integral_const_mul,
    integral_add hc.integrable_sq hr.integrable_sq,integral_const_mul] at H
  exact H

theorem approximate_pair (hf : Pull μ F R) (hg : Pull μ G R)
    (hu : MemLp (fun x => y x*u x) 2 μ) (hy : MemLp y 2 μ)
    (hL : 0 < L) (hp : Probes μ F G W R L s u y)
    {t : E → ℝ} (ht : MemLp t 2 volume)
    (htf : t ∘ F =ᵐ[μ] fun x => y x*u x) (htg : ∀ᵐ x ∂μ, t (G x) = 0)
    {f : E → ℝ} (h : Test f) :
    sq μ (fun x => y x*u x) ≤ 8*R*sq volume (t - P W L f) +
      12*(tol R)^2*R*sq volume (P W L f) + s^2*sq μ y := by
  obtain ⟨z,hz,hzero,hm⟩ := hp f h
  obtain ⟨hr,he⟩ := rad_sq h W hL.le
  have hd := ht.sub (h.op W L).mp
  have h₁ := hf _ hd
  have h₂ := hg _ hd
  have h₃ := hf _ hr
  have h₄ := hg _ hr
  refine (integrate_error (s:=s) (a:=tol R) hu hy h₁.1 h₂.1 h₃.1 h₄.1 hz hzero ?_).trans ?_
  · filter_upwards [htf,htg,hm] with x hF hG hx
    apply young_err (u:=u x) rfl
    simp only [Function.comp_apply,Pi.sub_apply] at hF ⊢
    rw [hF,hG]
    ring_nf at hx ⊢
    exact hx
  have hk := add_le_add h₃.2 h₄.2
  rw [he] at hk
  linarith only [add_le_add h₁.2 h₂.2,mul_le_mul_of_nonneg_left hk (sq_nonneg (tol R))]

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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

theorem probe_bound (hf : Pull μ F R) (hg : Pull μ G R) (hl : Lift μ F G R)
    (hR : 0 < R) (hu : MemLp (fun x => y x*u x) 2 μ) (hy : MemLp y 2 μ)
    (hL : 0 < L) (hp : Probes μ F G W R L s u y) :
    sq μ (fun x => y x*u x) ≤ 2*s^2*sq μ y := by
  let b := fun x => y x*u x
  obtain ⟨t,ht,hf',hg',hb⟩ := hl _ hu
  let T := ht.toLp _
  let A := fun v : Sq (volume : Measure E) =>
    8*R*‖T-v‖^2 + 12*(tol R)^2*R*‖v‖^2 + s^2*sq μ y
  have hsub : closure (image W L : Set (Sq (volume : Measure E))) ⊆
      {v | sq μ b ≤ A v} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by unfold A; fun_prop))
    rintro v ⟨f,h,hv⟩
    have hd : (⇑(T-v)) =ᵐ[volume] (t - P W L f) := by
      filter_upwards [Lp.coeFn_sub T v,ht.coeFn_toLp,hv] with x hx hx' hx''
      rw [hx,Pi.sub_apply,Pi.sub_apply,show T x = _ from hx',hx'']
    change sq μ b ≤ A v
    unfold A
    rw [← sq_lp' v,← sq_lp' (T-v),sq_congr hv,sq_congr hd]
    exact approximate_pair hf hg hu hy hL hp ht hf' hg' h
  have h₀ : sq μ b ≤ A T := hsub (dense W hL _)
  simp only [A,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_add] at h₀
  have h₁ : ‖T‖^2 ≤ R*sq μ b := (sq_lp ht).symm.trans_le hb
  have h₂ : 12*(tol R)^2*R*‖T‖^2 ≤ (12/64)*sq μ b := by
    refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 12*(tol R)^2*R by positivity)).trans_eq ?_
    unfold tol; field_simp; ring
  change sq μ b ≤ _
  linarith only [h₀,h₂,sq_nonneg' μ b]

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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X]
def Local (K : ℝ → Submodule ℝ (Sq μ)) (x : X) : Prop :=
  ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L in atTop, ∀ y ∈ (K L)ᗮ, sq (μ.restrict A) y ≤ ε*sq μ y

theorem local_of_probes {K : ℝ → Submodule ℝ (Sq μ)} {A B : Set X} {x : X}
    (ha : IsOpen A) (hx : x ∈ A) (hb : MeasurableSet B)
    (hu : Measurable u) (hh : ∀ x, |u x| ≤ 1)
    (he : ∀ᵐ t ∂μ, t ∈ A → t ∈ B ∧ u t = 1)
    (hR : 0 < R) (hf : Pull (μ.restrict B) F R) (hg : Pull (μ.restrict B) G R)
    (hl : Lift (μ.restrict B) F G R)
    (hk : ∀ s : ℝ, 0 < s → ∀ᶠ L in atTop,
      ∀ y ∈ (K L)ᗮ, Probes (μ.restrict B) F G W R L s u y) : Local K x := by
  refine ⟨A,ha,hx,fun ε hε => ?_⟩
  let r := Real.sqrt (ε/2)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hk r hr,eventually_gt_atTop (0:ℝ)] with L hL h₀
  intro y hy
  have hm : MemLp (fun t => y t*u t) 2 μ := by
    refine (Lp.memLp y).norm.mono' ((Lp.stronglyMeasurable y).measurable.mul hu).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hh t) (abs_nonneg _)).trans_eq (by simp)
  have h := probe_bound hf hg hl hR (hm.restrict B) ((Lp.memLp y).restrict B) h₀ (hL y hy)
  rw [show 2*r^2 = ε by unfold r; rw [Real.sq_sqrt (by positivity)]; ring] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (Lp.memLp y).integrable_sq
      (Eventually.of_forall (fun t => sq_nonneg _))) hε.le))
  rw [sq,sq,← integral_indicator ha.measurableSet,← integral_indicator hb]
  apply integral_mono_ae ((Lp.memLp y).integrable_sq.indicator ha.measurableSet)
    (hm.integrable_sq.indicator hb)
  filter_upwards [he] with t ht
  by_cases hA : t ∈ A
  · simp only [indicator_of_mem hA,indicator_of_mem (ht hA).1,(ht hA).2,mul_one,le_refl]
  rw [indicator_of_notMem hA]
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]

theorem compact_dense (K : ℝ → Submodule ℝ (Sq μ)) (h : ∀ x, Local K x) :
    ∀ᶠ L in atTop, ∀ y : Sq μ, y ∈ closure (K L : Set (Sq μ)) := by
  classical
  choose A ho hx hb using h
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover A ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let ε : ℝ := (I.card + 1 : ℝ)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ∀ᶠ L in atTop, ∀ i ∈ I, ∀ y ∈ (K L)ᗮ, sq (μ.restrict (A i)) y ≤ ε*sq μ y :=
    (eventually_all_finset _).mpr (fun i _ => hb i ε he)
  filter_upwards [h₁] with L hL
  intro v
  apply Neumann.close
  intro y hy
  let f := fun x => y x ^2
  let g := fun i => (A i).indicator f
  have hi (i : X) : Integrable (g i) μ :=
    (Lp.memLp y).integrable_sq.indicator (ho i).measurableSet
  have hs : sq μ y ≤ (∫ x, ∑ i ∈ I, g i x ∂μ) := by
    apply integral_mono (Lp.memLp y).integrable_sq (integrable_finset_sum _ (fun i _ => hi i))
    intro x
    obtain ⟨i,hix⟩ := mem_iUnion.mp (hI (mem_univ x))
    obtain ⟨hii,hx⟩ := mem_iUnion.mp hix
    calc
      _ = g i x := (indicator_of_mem hx f).symm
      _ ≤ _ := Finset.single_le_sum (f:=fun j => g j x)
          (fun j _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hii
  rw [integral_finset_sum _ (fun i _ => hi i)] at hs
  have hb : sq μ y ≤ I.card * (ε*sq μ y) := by
    refine hs.trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi'
    unfold g
    rw [integral_indicator (ho i).measurableSet]
    exact hL i hi' y hy
  have h₀ : sq μ y ≤ 0 := by
    unfold ε at hb
    field_simp at hb
    linarith
  rw [sq_lp'] at h₀
  have hh : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y])
  rw [hh,inner_zero_left]

end BoundaryArea.Flat
end
