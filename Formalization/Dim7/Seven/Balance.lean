import Seven.Weighted
import Seven.Angular

/-! 边界点对上的可积性、交换两端点后的面积估计与等号条件。 -/

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

def kernel (t a b : ℝ) := 1-Odd.E t b + wterm t a b
where wterm (t a b : ℝ) := Odd.w a * (b/t^6)

@[fun_prop] theorem kernel_meas {S : Type*} [MeasurableSpace S]
    {t a b : S → ℝ} (ht : Measurable t) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => kernel (t x) (a x) (b x)) := by
  unfold kernel kernel.wterm Odd.E
  fun_prop

theorem kernel_pair {t a b : ℝ} (ht : 0 < t) (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    2 ≤ kernel t a b + kernel t b a ∧
      (kernel t a b + kernel t b a = 2 → t = b) := by
  have H := Odd.pair ht ha hb
  have e : (kernel t a b + kernel t b a-2)*t^6 =
      a*Odd.w b+b*Odd.w a-(Odd.F t a+Odd.F t b) := by
    unfold kernel kernel.wterm Odd.F
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left (e.ge.trans' (sub_nonneg.mpr H.1)) (pow_pos ht 6)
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

def floorC (K : ℝ) := 192*(1+K^3)*K^2

theorem ray {D t a b K : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (hd : 0 < D) (hb : b ∈ Ioc (0:ℝ) 1) (hD : D*b ≤ (2*t)^6)
    (hk : 0 < K) (hs : 2*t ≤ K*b) :
    -floorC K ≤ D*kernel t a b ∧
    0 ≤ D*kernel t a b-gain D (2*t) b ∧
    D*kernel t a b-gain D (2*t) b ≤ 64*Odd.w a ∧
    (D*kernel t a b-gain D (2*t) b = 64*Odd.w a → D*b=(2*t)^6) := by
  have hw := Odd.w_pos (Ioc_subset_Icc_self ha)
  have he : D*kernel t a b-gain D (2*t) b = (D*b/t^6)*Odd.w a := by
    unfold kernel kernel.wterm gain
    rw [mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have hh : D*b/t^6 ≤ 64 := by rw [div_le_iff₀ (by positivity)]; linarith only [hD]
  have hp := hb.1
  have hn : 0 ≤ D*kernel t a b-gain D (2*t) b := by rw [he]; positivity
  refine ⟨(loss_gain hd (by positivity) hp hb.2 hD hk hs).trans (sub_nonneg.mp hn),hn,?_,?_⟩
  · rw [he]; exact mul_le_mul_of_nonneg_right hh hw.le
  rw [he]
  intro h
  have H := mul_right_cancel₀ hw.ne' h
  rw [div_eq_iff (by positivity)] at H
  linarith only [H]

theorem eq_ae_of_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g)
    (hi : (∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ) : f =ᵐ[μ] g := by
  have hn : 0 ≤ᵐ[μ] fun x => g x-f x := h.mono fun _ hx => sub_nonneg.mpr hx
  have he : (∫ x, g x-f x ∂μ) = 0 := by
    rw [integral_sub hg hf]
    exact sub_eq_zero.mpr (le_antisymm hi (integral_mono_ae hf hg h))
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp he).mono
    fun x hx => (sub_eq_zero.mp hx).symm

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem budget {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g w : X → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : Measurable f) (hg : Integrable g μ)
    (hg₀ : (∫ x, g x ∂μ) ≤ 0) (hw : Integrable w μ)
    (h : ∀ᵐ x ∂μ, -C ≤ f x ∧ 0 ≤ f x - g x ∧ f x - g x ≤ w x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ (∫ x, w x ∂μ) ∧
    (∫ x, ‖f x‖ ∂μ) ≤ (∫ x, w x ∂μ) + μ.real univ*(2*C) ∧
    ((∫ x, f x ∂μ) = (∫ x, w x ∂μ) → ∀ᵐ x ∂μ, f x - g x = w x) := by
  have H : Integrable (fun x => f x - g x) μ := by
    apply hw.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
    filter_upwards [h] with x hx
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg hx.2.1]
    exact hx.2.2
  have hi : Integrable f μ :=
    (H.add hg).congr (Eventually.of_forall fun x => sub_add_cancel (f x) (g x))
  have hl : (∫ x, f x ∂μ) ≤ (∫ x, w x ∂μ) := by
    have he := integral_mono_ae H hw (h.mono fun _ hx => hx.2.2)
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
  apply eq_ae_of_int H hw (h.mono fun _ hx => hx.2.2)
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

theorem pole {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    {F : X → Y} {D a b t : X → ℝ} {Q : Y → ℝ} {A K : ℝ}
    (hm : Measurable F) (hd : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (hf : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hq : Measurable Q) (hw : Integrable (fun x => 64*Odd.w (a x)) μ)
    (ha : ∀ᵐ x ∂μ, a x ∈ Ioc (0:ℝ) 1)
    (he : (∫ x, 64*Odd.w (a x) ∂μ) = A)
    (hk : 0 < K) (hs : Slices μ D (fun x => 2*t x) b)
    (mg : Measurable (fun x => gain (D x) (2*t x) (b x)))
    (h : ∀ x, 0 < D x → 0 < t x ∧ b x ∈ Ioc (0:ℝ) 1 ∧
      D x*b x ≤ (2*t x)^6 ∧ 2*t x ≤ K*b x ∧ Q (F x) = kernel (t x) (a x) (b x)) :
    Integrable Q ν ∧ (∫ y, Q y ∂ν) ≤ A ∧
    (∫ y, ‖Q y‖ ∂ν) ≤ A + μ.real univ*(2*floorC K) ∧
    ((∫ y, Q y ∂ν) = A → ∀ᵐ x ∂μ, 0 < D x ∧ D x*b x = (2*t x)^6) := by
  let f := fun x => D x * Q (F x)
  let g := fun x => gain (D x) (2*t x) (b x)
  have H := hs.estimate mg hn (fun x hx => by
    obtain ⟨ht,hb,hD,_⟩ := h x hx
    exact ⟨by positivity,hb.1,hb.2,hD⟩)
  have hc : 0 ≤ floorC K := by unfold floorC; positivity
  have hu : ∀ᵐ x ∂μ, -floorC K ≤ f x ∧ 0 ≤ f x-g x ∧ f x-g x ≤ 64*Odd.w (a x) := by
    filter_upwards [ha] with x hx
    rcases (hn x).eq_or_lt with hh|hh
    · simp only [f,g,gain,← hh,zero_mul,sub_zero]
      exact ⟨by linarith,le_rfl,mul_nonneg (by norm_num) (Odd.w_pos (Ioc_subset_Icc_self hx)).le⟩
    obtain ⟨ht,hb,hD,hl,hQ⟩ := h x hh
    have R := ray hx ht hh hb hD hk hl
    unfold f g
    rw [hQ]
    exact ⟨R.1,R.2.1,R.2.2.1⟩
  obtain ⟨hi,hle,hbnd,heq⟩ := budget hc (hd.mul (hq.comp hm)) H.1 H.2 hw hu
  have hc' := signed_change hm hd hn hf hq
  rw [he] at hle hbnd
  rw [hc'.2,(signed_change hm hd hn hf hq.norm).2]
  refine ⟨hc'.1.mpr hi,hle,?_,?_⟩
  · simpa only [f,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _)] using hbnd
  intro hl
  filter_upwards [heq (hl.trans he.symm),ha] with x hx hax
  change D x * Q (F x)-gain (D x) (2*t x) (b x) = 64*Odd.w (a x) at hx
  rcases (hn x).eq_or_lt with hh|hh
  · simp only [gain,← hh,zero_mul,sub_zero] at hx
    linarith [Odd.w_pos (Ioc_subset_Icc_self hax)]
  obtain ⟨ht,hb,hD,hl',hQ⟩ := h x hh
  rw [hQ] at hx
  exact ⟨hh,(ray hax ht hh hb hD hk hl').2.2.2 hx⟩

end BoundaryArea.Collar
end
