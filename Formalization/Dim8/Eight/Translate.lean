import Eight.LocalEstimate

/-! 在开凸集内由任意平移方向的能量衰减推出几乎处处常数。 -/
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

variable {A U : Set E} {v : E} {f y : E → ℝ}
local notation "I" => Icc (0:ℝ) 1

theorem shift_bound (ha : MeasurableSet A) (hf : MemLp f 2 (volume.restrict A))
    (hs : ∀ x ∈ U, x+v ∈ A) :
    MemLp (fun x => f (x+v)) 2 (volume.restrict U) ∧
      sq (volume.restrict U) (fun x => f (x+v)) ≤ sq (volume.restrict A) f := by
  have hp := (measurePreserving_add_right volume v).restrict_preimage ha
  have hm : MemLp f 2 (Measure.map (fun x => x+v) (volume.restrict ((fun x => x+v) ⁻¹' A))) :=
    hp.map_eq.symm ▸ hf
  have hk : MemLp (fun x => f (x+v)) 2 (volume.restrict ((fun x => x+v) ⁻¹' A)) :=
    hm.comp_of_map hp.measurable.aemeasurable
  have hs' : volume.restrict U ≤ volume.restrict ((fun x => x+v) ⁻¹' A) :=
    Measure.restrict_mono (fun x hx => hs x hx) le_rfl
  refine ⟨hk.mono_measure hs',(integral_mono_measure hs'
    (Eventually.of_forall fun _ => sq_nonneg _) hk.integrable_sq).trans_eq ?_⟩
  exact hp.integral_comp (MeasurableEquiv.addRight v).measurableEmbedding (fun y => f y ^ 2)

theorem unit_average {q : ℝ → ℝ} (h : ContinuousOn q I) :
    (∫ t in I, q t)^2 ≤ ∫ t in I, (q t)^2 := by
  let a := ∫ t in I, q t
  have h₁ := (h.pow 2).integrableOn_compact isCompact_Icc (μ:=volume)
  have h₂ := (h.integrableOn_compact isCompact_Icc (μ:=volume)).const_mul (2*a)
  have h₃ : Integrable (fun _ => a^2) (volume.restrict I) := integrable_const _
  have hh : 0 ≤ ∫ t in I, ((q t)^2 - 2*a*(q t) + a^2) :=
    integral_nonneg (fun t => show (0:ℝ) ≤ q t ^2 - 2*a*q t+a^2 by nlinarith [sq_nonneg (q t-a)])
  erw [integral_add (h₁.sub h₂) h₃,integral_sub h₁ h₂,integral_const_mul,
    setIntegral_const] at hh
  simp only [Measure.real,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,
    one_smul] at hh
  unfold a at hh
  linarith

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

variable {A U : Set E} {v : E} {f y : E → ℝ}
local notation "I" => Icc (0:ℝ) 1

theorem measurable_D (v : E) (f : E → ℝ) : Measurable (D v f) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ f)

theorem slide_point (ha : Convex ℝ A) (hf : ∀ x ∈ A, ContDiffAt ℝ 3 f x)
    {x : E} (hx : x ∈ A) (hy : x+v ∈ A) :
    (f (x+v) - f x)^2 ≤ ∫ t in I, (D v f (x+t • v))^2 := by
  let l := fun t : ℝ => x+t • v
  have hl (t) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h₁ (t) (ht : t ∈ I) : ContDiffAt ℝ 3 f (l t) := hf _ (ha.add_smul_mem hx hy ht)
  have h₂ : ContinuousOn (fun t => D v f (l t)) I := by
    intro t ht
    have hd : ContinuousAt (D v f) (l t) :=
      ((h₁ t ht).fderiv_right (m:=2) (by norm_num)).continuousAt.clm_apply continuousAt_const
    exact (hd.comp (hl t).continuousAt).continuousWithinAt
  have h₃ : (∫ t in I, D v f (l t)) = f (x+v)-f x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f ∘ l)]
    · simp [l]
    · rw [uIcc_of_le zero_le_one]
      exact fun t ht => ((h₁ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact h₂
  rw [← h₃]
  exact unit_average h₂

theorem slide_swap (ha : MeasurableSet A) (hf : MemLp f 2 (volume.restrict A))
    (hm : Measurable f) (hv : ∀ t ∈ I, ∀ x ∈ U, x+t • v ∈ A) :
    Integrable (fun x => ∫ t in I, (f (x+t • v))^2) (volume.restrict U) ∧
    (∫ x in U, ∫ t in I, (f (x+t • v))^2) ≤ sq (volume.restrict A) f := by
  let G := fun (x : E) (t : ℝ) => (f (x+t • v))^2
  let ν : Measure E := volume.restrict U
  let ρ : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hG : Measurable (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hk (t) (ht : t ∈ I) := shift_bound ha hf (hv t ht)
  have hn : Integrable (Function.uncurry G) (ν.prod ρ) := by
    apply (integrable_prod_iff' hG.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => (hk t ht).1.integrable_sq,?_⟩
    apply Integrable.of_bound _ (sq (volume.restrict A) f)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Function.uncurry,G,Real.norm_eq_abs,abs_sq]
      rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      exact (hk t ht).2
    exact hG.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
  refine ⟨hn.integral_prod_left,?_⟩
  change (∫ x, ∫ t, G x t ∂ρ ∂ν) ≤ _
  rw [integral_integral_swap hn]
  have h₁ : (∫ _t, sq (volume.restrict A) f ∂ρ) = sq (volume.restrict A) f := by
    simp [ρ,Measure.real]
  refine (integral_mono_ae hn.integral_prod_right (integrable_const _) ?_).trans_eq h₁
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (hk t ht).2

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

variable {A U : Set E} {v : E} {f y : E → ℝ}
local notation "I" => Icc (0:ℝ) 1

theorem slide_bound (ha : MeasurableSet A) (hc : Convex ℝ A)
    (hu : MeasurableSet U) (hs : U ⊆ A) (hv : ∀ x ∈ U, x+v ∈ A)
    (hy : MemLp y 2 (volume.restrict A)) (hf : ∀ x ∈ A, ContDiffAt ℝ 3 f x)
    (hd : MemLp (D v f) 2 (volume.restrict A))
    (he : MemLp (fun x => f x-y x) 2 (volume.restrict A)) :
    sq (volume.restrict U) (fun x => y (x+v)-y x) ≤
      3*sq (volume.restrict A) (D v f) + 6*sq (volume.restrict A) (fun x => f x-y x) := by
  have hsl (t) (ht : t ∈ I) (x) (hx : x ∈ U) : x + t • v ∈ A :=
    hc.add_smul_mem (hs hx) (hv _ hx) ht
  obtain ⟨hi,hi'⟩ := slide_swap ha hd (measurable_D _ _) hsl
  have h₁ := (shift_bound ha hy hv).1.sub (hy.mono_measure (Measure.restrict_mono hs le_rfl))
  obtain ⟨h₂,h₂'⟩ := shift_bound ha he hv
  have h₃ := he.mono_measure (Measure.restrict_mono hs le_rfl)
  have h₃' := integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall (fun x => sq_nonneg (f x-y x))) he.integrable_sq
  let g := fun x => ∫ t in I, (D v f (x+t • v))^2
  have h₄ : Integrable (fun x => 3*g x + 3*(f (x+v)-y (x+v))^2 + 3*(f x-y x)^2)
      (volume.restrict U) :=
    ((hi.const_mul _).add (h₂.integrable_sq.const_mul _)).add (h₃.integrable_sq.const_mul _)
  have hh : sq (volume.restrict U) (fun x => y (x+v)-y x) ≤
      ∫ x in U, 3*g x + 3*(f (x+v)-y (x+v))^2 + 3*(f x-y x)^2 := by
    apply integral_mono_ae h₁.integrable_sq h₄
    filter_upwards [ae_restrict_mem hu] with x hx
    have he (a b c : ℝ) : (a+b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
      nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
    have hm := he (f (x+v)-f x) (y (x+v)-f (x+v)) (f x-y x)
    change (y (x+v)-y x)^2 ≤ 3*g x + 3*(f (x+v)-y (x+v))^2 + 3*(f x-y x)^2
    unfold g
    linarith only [hm,slide_point hc hf (hs hx) (hv _ hx)]
  refine hh.trans ?_
  erw [integral_add ((hi.const_mul _).add (h₂.integrable_sq.const_mul _))
    (h₃.integrable_sq.const_mul _),integral_add (hi.const_mul _) (h₂.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold sq at *
  linarith only [hi',h₂',h₃']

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

variable {A U : Set E} {v : E} {f y : E → ℝ}
local notation "I" => Icc (0:ℝ) 1

def NearConst (y : E → ℝ) (A : Set E) : Prop :=
  ∀ v : E, ∀ ε : ℝ, 0 < ε → ∃ f : E → ℝ,
    (∀ x ∈ A, ContDiffAt ℝ 3 f x) ∧
    MemLp (D v f) 2 (volume.restrict A) ∧
    MemLp (fun x => f x - y x) 2 (volume.restrict A) ∧
    3*sq (volume.restrict A) (D v f) + 6*sq (volume.restrict A) (fun x => f x-y x) < ε

theorem slide_zero (ha : MeasurableSet A) (hc : Convex ℝ A)
    (hy : MemLp y 2 (volume.restrict A)) (hf : NearConst y A) (v : E) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ A → x+v ∈ A → y (x+v) = y x := by
  let U := A ∩ (fun t => t+v) ⁻¹' A
  have hu : MeasurableSet U := ha.inter (ha.preimage (by fun_prop))
  have hs : U ⊆ A := inter_subset_left
  have hv : ∀ x ∈ U, x+v ∈ A := fun _ hx => hx.2
  have hm : MemLp (fun x => y (x+v)-y x) 2 (volume.restrict U) :=
    (shift_bound ha hy hv).1.sub (hy.mono_measure (Measure.restrict_mono hs le_rfl))
  have he : sq (volume.restrict U) (fun x => y (x+v)-y x) = 0 := by
    refine le_antisymm ?_ (sq_nonneg' _ _)
    by_contra! hp
    obtain ⟨f,h,h₁,h₂,h₃⟩ := hf v _ hp
    exact (slide_bound ha hc hu hs hv hy h h₁ h₂).not_gt h₃
  have h : ∀ᵐ x ∂volume.restrict U, y (x+v) = y x := by
    rw [sq_lp hm] at he
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
    filter_upwards [hm.coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx h₀
    rw [hz] at hx
    exact sub_eq_zero.mp (hx.symm.trans h₀)
  filter_upwards [(ae_restrict_iff' hu).mp h] with x hx h₁ h₂ using hx ⟨h₁,h₂⟩

theorem local_const (ha : MeasurableSet A) (hc : Convex ℝ A) (hm : Measurable y)
    (hy : MemLp y 2 (volume.restrict A)) (hf : NearConst y A) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict A, y x = c := by
  let P := fun (v x : E) => x ∈ A → x+v ∈ A → y (x+v) = y x
  have hP : MeasurableSet {z : E × E | P z.1 z.2} := by
    have hm' : Measurable (fun z : E × E => z.2+z.1) := by fun_prop
    simp only [P,imp_iff_not_or,setOf_or]
    exact (ha.preimage measurable_snd).compl.union
      ((ha.preimage hm').compl.union (measurableSet_eq_fun (hm.comp hm') (hm.comp measurable_snd)))
  have h₁ : ∀ᵐ x ∂volume, ∀ᵐ v ∂volume, P v x :=
    (Measure.ae_ae_comm hP).mp (Eventually.of_forall (slide_zero ha hc hy hf))
  by_cases hn : ∃ x ∈ A, ∀ᵐ v ∂volume, P v x
  · obtain ⟨x,hx,h⟩ := hn
    refine ⟨y x,(ae_restrict_iff' ha).mpr ?_⟩
    have hp := measurePreserving_add_left volume x
    have hu : MeasurableSet {z | z ∈ A → y z = y x} := by
      simp only [imp_iff_not_or,setOf_or]
      exact ha.compl.union (measurableSet_eq_fun hm measurable_const)
    have h₂ := ae_map_iff (μ:=volume) hp.measurable.aemeasurable (p:=fun z => z ∈ A → y z = y x) hu
    rw [hp.map_eq] at h₂
    exact h₂.mpr (h.mono fun v hv => hv hx)
  refine ⟨0,(ae_restrict_iff' ha).mpr ?_⟩
  filter_upwards [h₁] with x hx h using (hn ⟨x,h,hx⟩).elim

end BoundaryArea.Flat
end
