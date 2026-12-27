import Eight.Weighted
import Eight.Comparison

/-! 边界点对上的可积性、交换两端点后的面积估计与等号条件。 -/

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

def kernel (t a b : ℝ) := 1-Eighth.E t b + wterm t a b
where wterm (t a b : ℝ) := Eighth.w a * (b/t^7)

@[fun_prop] theorem kernel_meas {S : Type*} [MeasurableSpace S]
    {t a b : S → ℝ} (ht : Measurable t) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => kernel (t x) (a x) (b x)) := by
  have hm : Measurable (fun x => Eighth.E (t x) (b x)) :=
    Measurable.comp (f:=fun x => (t x,b x)) Eighth.E_meas (ht.prodMk hb)
  exact (measurable_const.sub hm).add ((Eighth.w_meas.comp ha).mul (hb.div (ht.pow_const 7)))

theorem kernel_pair {t a b : ℝ} (ht : 0 < t) (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    2 ≤ kernel t a b + kernel t b a ∧
      (kernel t a b + kernel t b a = 2 → t = b) := by
  have H := Eighth.pair ht ha hb
  have e : (kernel t a b + kernel t b a-2)*t^7 =
      a*Eighth.w b+b*Eighth.w a-(Eighth.F t a+Eighth.F t b) := by
    unfold kernel kernel.wterm Eighth.F
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left (e.ge.trans' (sub_nonneg.mpr H.1)) (pow_pos ht 7)
  intro h
  exact (H.2 (by rw [h,sub_self,zero_mul] at e;linarith only [e])).2

theorem signed_change {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} {D : X → ℝ} {G : Y → ℝ}
    (hm : Measurable F) (hd : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (hf : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hg : Measurable G) :
    (Integrable G ν ↔ Integrable (fun x => D x * G (F x)) μ) ∧
    (∫ y, G y ∂ν) = ∫ x, D x * G (F x) ∂μ := by
  have hp : ∀ᵐ x ∂μ, ENNReal.ofReal (D x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hf,integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
    integrable_withDensity_iff hd.ennreal_ofReal hp,
    integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal hp]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hn _), smul_eq_mul,mul_comm,iff_self,
    and_self]

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open Eighth
def credit (m t b : ℝ) := scale * (31/2)*spec m t b

def Spectral {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (t b : Y → ℝ) :=
  ∃ m : ℝ, Integrable (fun y => credit m (t y) (b y)) ν ∧
    0 ≤ ∫ y, credit m (t y) (b y) ∂ν

theorem ray {D t a b : ℝ} (m : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (hd : 0 < D) (hb : b ∈ Ioc (0:ℝ) 1) (hD : D*b ≤ (2*t)^7) :
    -128 ≤ D*kernel t a b ∧
    D*kernel t a b-(gain (radial m) D (2*t) b-D*credit m t b) ≤ 128*w a ∧
    (D*kernel t a b-(gain (radial m) D (2*t) b-D*credit m t b) = 128*w a → D*b=(2*t)^7) := by
  have hw := w_pos (Ioc_subset_Icc_self ha)
  have hb' := hb.1
  have ht' : 0 < t^7 := by positivity
  have h₁ : D*b/t^7 ≤ 128 := (div_le_iff₀ ht').mpr (by linarith only [hD])
  have h₂ : t^7*Eighth.E t b ≤ b*w b := by
    have h := (pair ht hb hb).1
    unfold F at h
    linarith only [h]
  have h₃ : D*Eighth.E t b ≤ 128 := by
    calc
      _ ≤ D*(b*w b/t^7) := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht').mpr
        (by rw [mul_comm]; exact h₂)) hd.le
      _ = D*b/t^7*w b := by ring
      _ ≤ 128*w b := mul_le_mul_of_nonneg_right h₁ (w_pos (Ioc_subset_Icc_self hb)).le
      _ ≤ 128 := by unfold w; linarith only [angle_le (Ioc_subset_Icc_self hb)]
  have he : D*kernel t a b = D-D*Eighth.E t b+(D*b/t^7)*w a := by
    unfold kernel kernel.wterm; ring
  have hg : gain (radial m) D (2*t) b = -D*scale*drift m t b := by
    change Eighth.W m (2*t)*raw D (2*t) b + (-Eighth.dW m (2*t)*(1-b^2))/b*D = _
    rw [Eighth.W,if_pos (by positivity),Eighth.dW,mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0)]
    unfold raw drift
    field_simp
    ring
  have hx : D*kernel t a b-(gain (radial m) D (2*t) b-D*credit m t b) ≤ (D*b/t^7)*w a := by
    rw [hg,he,credit]
    linarith only [mul_le_mul_of_nonneg_left (maximizing ht hb' m) hd.le]
  refine ⟨by linarith only [he,h₃,hd,show 0 ≤ D*b/t^7*w a by positivity],
    hx.trans (mul_le_mul_of_nonneg_right h₁ hw.le),?_⟩
  intro h
  have hh := le_of_mul_le_mul_right (h ▸ hx : 128*w a ≤ (D*b/t^7)*w a) hw
  linarith only [(le_div_iff₀ ht').mp hh,hD]

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem eq_ae_of_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g)
    (hi : (∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ) : f =ᵐ[μ] g := by
  have hn : 0 ≤ᵐ[μ] fun x => g x-f x := h.mono fun _ hx => sub_nonneg.mpr hx
  have he : (∫ x, g x-f x ∂μ) = 0 := by
    rw [integral_sub hg hf]
    exact sub_eq_zero.mpr (le_antisymm hi (integral_mono_ae hf hg h))
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp he).mono
    fun x hx => (sub_eq_zero.mp hx).symm

theorem budget {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g w : X → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : Measurable f) (hg : Integrable g μ)
    (hg₀ : (∫ x, g x ∂μ) ≤ 0) (hw : Integrable w μ)
    (h : ∀ᵐ x ∂μ, -C ≤ f x ∧ f x - g x ≤ w x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ (∫ x, w x ∂μ) ∧
    (∫ x, ‖f x‖ ∂μ) ≤ (∫ x, w x ∂μ) + μ.real univ*(2*C) ∧
    ((∫ x, f x ∂μ) = (∫ x, w x ∂μ) → ∀ᵐ x ∂μ, f x - g x = w x) := by
  have hi : Integrable f μ := by
    apply ((hw.add hg).add (integrable_const (2*C))).mono' hf.aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_le]
    simp only [Pi.add_apply]
    constructor <;> linarith only [hx.1,hx.2,hc]
  have H : Integrable (fun x => f x - g x) μ := hi.sub hg
  have hl : (∫ x, f x ∂μ) ≤ (∫ x, w x ∂μ) := by
    have he := integral_mono_ae H hw (h.mono fun _ hx => hx.2)
    rw [integral_sub hi hg] at he
    linarith
  refine ⟨hi,hl,?_,?_⟩
  · have hb : (∫ x, ‖f x‖ ∂μ) ≤ ∫ x, f x+2*C ∂μ := by
      apply integral_mono_ae hi.norm (hi.add (integrable_const (2*C)))
      filter_upwards [h] with x hx
      rw [Pi.add_apply,Real.norm_eq_abs,abs_le]
      have hn := hx.1
      constructor <;> linarith
    rw [integral_add hi (integrable_const (2*C)), integral_const, smul_eq_mul] at hb
    linarith
  intro he
  apply eq_ae_of_int H hw (h.mono fun _ hx => hx.2)
  rw [integral_sub hi hg,he]
  linarith

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem joint {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {Q : Y × Y → ℝ} {C A : ℝ} (hQ : Measurable Q) (ha : 0 ≤ A)
    (hp : ∀ x, Integrable (fun y => Q (x,y)) ν ∧
      (∫ y, Q (x,y) ∂ν) ≤ A ∧ (∫ y, ‖Q (x,y)‖ ∂ν) ≤ C)
    (hl : ∀ x, ∀ᵐ y ∂ν, 2 ≤ Q (x,y)+Q (y,x)) :
    ν.real univ ≤ A ∧ (ν.real univ = A → ∀ᵐ x ∂ν, (∫ y, Q (x,y) ∂ν) = A ∧
        ∀ᵐ y ∂ν, Q (x,y)+Q (y,x) = 2) := by
  have hi : Integrable Q (ν.prod ν) := by
    rw [integrable_prod_iff hQ.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (hp x).1,?_⟩
    apply (integrable_const C).mono' hQ.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact (hp x).2.2
  have hl' : ∀ᵐ z ∂ν.prod ν, 2 ≤ Q z + Q z.swap := by
    have him : MeasurableSet {z | (2:ℝ) ≤ Q z + Q z.swap} :=
      measurableSet_le measurable_const (hQ.add (hQ.comp measurable_swap))
    exact (Measure.ae_prod_iff_ae_ae him).mpr (Eventually.of_forall hl)
  have hn : ∀ᵐ x ∂ν, (∫ y, Q (x,y) ∂ν) ≤ A := Eventually.of_forall fun x => (hp x).2.1
  have he := integral_mono_ae hi.integral_prod_left (integrable_const A) hn
  have he' : (∫ z, Q z ∂ν.prod ν) ≤ ν.real univ * A := by
    rw [integral_prod Q hi]
    simpa only [integral_const,smul_eq_mul] using he
  have H := integral_mono_ae (integrable_const (2:ℝ)) (hi.add hi.swap) hl'
  have es : (∫ z, (Q ∘ Prod.swap) z ∂ν.prod ν) = ∫ z, Q z ∂ν.prod ν := integral_prod_swap Q
  have em : (ν.prod ν).real univ = ν.real univ * ν.real univ := by
    simpa using measureReal_prod_prod (μ:=ν) (ν:=ν) univ univ
  have e : (∫ z, (Q + Q ∘ Prod.swap) z ∂ν.prod ν) =
      (∫ z, Q z ∂ν.prod ν) + (∫ z, Q z ∂ν.prod ν) := by
    simp only [Pi.add_apply,integral_add hi hi.swap, es]
  rw [integral_const,smul_eq_mul,em,e] at H
  constructor
  · by_contra! h
    linarith [mul_pos (ha.trans_lt h) (sub_pos.mpr h)]
  intro h
  have h₁ := eq_ae_of_int hi.integral_prod_left (integrable_const A) hn (by
    rw [integral_const,smul_eq_mul,← integral_prod Q hi,← h]
    linarith)
  have h₂ := eq_ae_of_int (integrable_const (2:ℝ)) (hi.add hi.swap) hl' (by
    rw [integral_const,smul_eq_mul,em,e]
    rw [← h] at he'
    linarith)
  filter_upwards [h₁,Measure.ae_ae_of_ae_prod h₂] with x hx hy
  exact ⟨hx,hy.mono fun _ h' => h'.symm⟩

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open Eighth
theorem pole {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    {F : X → Y} {D a b t : X → ℝ} {Q P : Y → ℝ} {A m : ℝ}
    (hm : Measurable F) (hd : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (hf : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hq : Measurable Q) (hw : Integrable (fun x => 128*w (a x)) μ)
    (ha : ∀ᵐ x ∂μ, a x ∈ Ioc (0:ℝ) 1)
    (he : (∫ x, 128*w (a x) ∂μ) = A)
    (hs : Slices (radial m) μ D (fun x => 2*t x) b)
    (mg : Measurable (fun x => gain (radial m) (D x) (2*t x) (b x)))
    (mp : Measurable P) (ip : Integrable P ν) (hp : 0 ≤ ∫ y, P y ∂ν)
    (h : ∀ x, 0 < D x → 0 < t x ∧ b x ∈ Ioc (0:ℝ) 1 ∧
      D x*b x ≤ (2*t x)^7 ∧ Q (F x) = kernel (t x) (a x) (b x) ∧ P (F x) = credit m (t x) (b x)) :
    Integrable Q ν ∧ (∫ y, Q y ∂ν) ≤ A ∧
    (∫ y, ‖Q y‖ ∂ν) ≤ A + μ.real univ*(2*128) ∧
    ((∫ y, Q y ∂ν) = A → ∀ᵐ x ∂μ, 0 < D x ∧ D x*b x = (2*t x)^7) := by
  let f := fun x => D x * Q (F x)
  let g := fun x => gain (radial m) (D x) (2*t x) (b x) - D x * P (F x)
  have H := hs.estimate mg hn (fun x hx => by
    obtain ⟨ht,hb,hD,_⟩ := h x hx
    exact ⟨by positivity,hb.1,hb.2,hD⟩)
  have hc := signed_change hm hd hn hf mp
  have ih := hc.1.mp ip
  have ig : Integrable g μ := H.1.sub ih
  have neg : (∫ x, g x ∂μ) ≤ 0 := by
    rw [hc.2] at hp
    unfold g
    rw [integral_sub H.1 ih]
    exact sub_nonpos.mpr (H.2.trans hp)
  have hu : ∀ᵐ x ∂μ, -128 ≤ f x ∧ f x-g x ≤ 128*w (a x) := by
    filter_upwards [ha] with x hx
    rcases (hn x).eq_or_lt with hh|hh
    · simp only [f,g,gain,raw,← hh,zero_mul,mul_zero,sub_zero,add_zero]
      exact ⟨by norm_num,mul_nonneg (by norm_num) (w_pos (Ioc_subset_Icc_self hx)).le⟩
    obtain ⟨ht,hb,hD,hQ,hP⟩ := h x hh
    have R := ray m hx ht hh hb hD
    unfold f g
    rw [hQ,hP]
    exact ⟨R.1,R.2.1⟩
  obtain ⟨hi,hle,hbnd,heq⟩ := budget (by norm_num : (0:ℝ) ≤ 128) (hd.mul (hq.comp hm)) ig neg hw hu
  have hc' := signed_change hm hd hn hf hq
  rw [he] at hle hbnd
  rw [hc'.2,(signed_change hm hd hn hf hq.norm).2]
  refine ⟨hc'.1.mpr hi,hle,?_,?_⟩
  · simpa only [f,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _)] using hbnd
  intro hl
  filter_upwards [heq (hl.trans he.symm),ha] with x hx hax
  change f x - g x = 128*w (a x) at hx
  unfold f g at hx
  rcases (hn x).eq_or_lt with hh|hh
  · simp only [gain,raw,← hh,zero_mul,mul_zero,sub_zero,add_zero] at hx
    linarith [w_pos (Ioc_subset_Icc_self hax)]
  obtain ⟨ht,hb,hD,hQ,hP⟩ := h x hh
  rw [hQ,hP] at hx
  exact ⟨hh,(ray m hax ht hh hb hD).2.2 hx⟩

end BoundaryArea.Collar
end
