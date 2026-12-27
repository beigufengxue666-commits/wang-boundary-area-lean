import Eight.LocalEstimate

/-! 局部测度的双向比较。两支的像不交时，第一支上的 L² 数据可以提升为在另一支上为零的欧氏函数。 -/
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

variable {r : ℝ≥0} {U : Set X}

theorem control {ν : Measure X} (h : μ ≤ (r:ℝ≥0∞) • ν)
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    MemLp f 2 μ ∧ sq μ f ≤ r*sq ν f := by
  have h' := hf.smul_measure (c:=(r:ℝ≥0∞)) (by simp)
  refine ⟨h'.mono_measure h,?_⟩
  unfold sq
  refine (integral_mono_measure h (Eventually.of_forall fun _ => sq_nonneg _) h'.integrable_sq).trans_eq ?_
  rw [integral_smul_measure, ENNReal.coe_toReal,smul_eq_mul]

theorem pull_of_map (hm : AEMeasurable F μ)
    (h : Measure.map F μ ≤ (r:ℝ≥0∞) • volume) : Pull μ F r := by
  intro v hv
  obtain ⟨hw,he⟩ := control h hv
  refine ⟨hw.comp_of_map hm,le_trans (le_of_eq ?_) he⟩
  exact (integral_map hm hw.integrable_sq.aestronglyMeasurable).symm

theorem lift_of_map (hm : AEMeasurable F (μ.restrict U)) (hu : MeasurableSet U)
    (he : MeasurableEmbedding (fun x : U => F x)) (hd : Disjoint (F '' U) (G '' U))
    (h : volume.restrict (F '' U) ≤ (r:ℝ≥0∞) • Measure.map F (μ.restrict U)) :
    Lift (μ.restrict U) F G r := by
  intro b hb
  have hs : MeasurableSet (F '' U) := by
    rw [show F '' U = (fun x : U => F x) '' univ by rw [image_univ]; exact (Set.image_eq_range _ _ )]
    exact he.measurableSet_image' MeasurableSet.univ
  let w := hb.toLp b
  obtain ⟨f,hf,hg⟩ := he.exists_measurable_extend
    ((Lp.stronglyMeasurable w).measurable.comp measurable_subtype_coe) (fun _ => inferInstance)
  let t := (F '' U).indicator f
  have ht : Measurable t := hf.indicator hs
  have h₁ : t ∘ F =ᵐ[μ.restrict U] b := by
    filter_upwards [ae_restrict_mem hu,hb.coeFn_toLp] with x hx hw
    have hi : f (F x) = w x := congrFun hg ⟨x,hx⟩
    exact (indicator_of_mem (mem_image_of_mem F hx) f).trans (hi.trans hw)
  have h₂ : ∀ᵐ x ∂μ.restrict U, t (G x) = 0 :=
    (ae_restrict_mem hu).mono fun x hx =>
      indicator_of_notMem (Set.disjoint_right.mp hd (mem_image_of_mem G hx)) _
  have h₃ : MemLp t 2 (Measure.map F (μ.restrict U)) :=
    (memLp_map_measure_iff ht.aestronglyMeasurable hm).mpr (hb.ae_eq h₁.symm)
  obtain ⟨h₄,h₅⟩ := control h h₃
  have hk : (F '' U).indicator t = t := by simp [t,Set.indicator_indicator]
  have h₆ : MemLp t 2 volume := hk ▸ (memLp_indicator_iff_restrict hs).mpr h₄
  refine ⟨t,h₆,h₁,h₂,?_⟩
  have hh : sq volume t = sq (volume.restrict (F '' U)) t := by
    rw [sq,sq,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ F '' U <;> simp [hx,t]
  rw [hh]
  refine h₅.trans_eq (congrArg (fun z : ℝ => (r:ℝ)*z) ?_)
  unfold sq
  rw [integral_map hm h₃.integrable_sq.aestronglyMeasurable]
  exact sq_congr h₁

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

variable {r : ℝ≥0} {U : Set X}

structure Compare (μ : Measure X) (U : Set X) (F : X → E) (r : ℝ≥0) : Prop where
  lower : ∀ T : Set X, MeasurableSet T → T ⊆ U → μ T ≤ (r:ℝ≥0∞)*volume (F '' T)
  upper : ∀ T : Set X, MeasurableSet T → T ⊆ U → volume (F '' T) ≤ (r:ℝ≥0∞)*μ T

theorem Compare.mono {V : Set X} {c : ℝ≥0} (h : Compare μ U F r) (hv : V ⊆ U)
    (hr : r ≤ c) : Compare μ V F c where
  lower T hm ht := (h.lower T hm (ht.trans hv)).trans
    (mul_le_mul_right' (ENNReal.coe_le_coe.mpr hr) _)
  upper T hm ht := (h.upper T hm (ht.trans hv)).trans
    (mul_le_mul_right' (ENNReal.coe_le_coe.mpr hr) _)

variable [TopologicalSpace X] [BorelSpace X]

theorem pre (hu : MeasurableSet U) (hc : ContinuousOn F U)
    {T : Set E} (ht : MeasurableSet T) : MeasurableSet (F ⁻¹' T ∩ U) := by
  have h₁ := (MeasurableEmbedding.subtype_coe hu).measurableSet_image'
    ((continuousOn_iff_continuous_restrict.mp hc).measurable ht)
  convert h₁ using 1
  ext x
  simp [Set.restrict, and_comm]

theorem Compare.map (h : Compare μ U F r) (hu : MeasurableSet U) (hc : ContinuousOn F U) :
    Measure.map F (μ.restrict U) ≤ (r:ℝ≥0∞) • volume ∧
    volume.restrict (F '' U) ≤ (r:ℝ≥0∞) • Measure.map F (μ.restrict U) := by
  have hm := hc.aemeasurable (μ:=μ) hu
  constructor
  · apply Measure.le_iff.mpr
    intro T ht
    rw [Measure.map_apply_of_aemeasurable hm ht,Measure.restrict_apply' hu,Measure.smul_apply,
      smul_eq_mul]
    exact (h.lower _ (pre hu hc ht) inter_subset_right).trans (mul_le_mul_left'
      (measure_mono (show F '' (F ⁻¹' T ∩ U) ⊆ T by rintro _ ⟨x,hx,rfl⟩; exact hx.1)) _)
  apply Measure.le_iff.mpr
  intro T ht
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable hm ht,
    Measure.restrict_apply' hu,Measure.restrict_apply ht]
  have he : T ∩ (F '' U) = F '' (F ⁻¹' T ∩ U) := by
    ext x
    constructor
    · rintro ⟨ha,z,hz,rfl⟩
      exact ⟨z,⟨ha,hz⟩,rfl⟩
    rintro ⟨z,⟨ha,hz⟩,rfl⟩
    exact ⟨ha,z,hz,rfl⟩
  rw [he]
  exact h.upper _ (pre hu hc ht) inter_subset_right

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

variable {r : ℝ≥0} {U : Set X}

theorem Compare.comp [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {V : Set E} {D : E → E} {c : ℝ≥0} (h : Compare μ U F r)
    (k : Compare volume V D c) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hm : MapsTo F U V) : Compare μ U (D ∘ F) (r*c) := by
  have ht (T : Set X) (ht : MeasurableSet T) (hh : T ⊆ U) :
      MeasurableSet (F '' T) := ht.image_of_continuousOn_injOn (hc.mono hh) (hi.mono hh)
  have hs (T : Set X) (hh : T ⊆ U) : F '' T ⊆ V := (hm.mono_left hh).image_subset
  constructor
  · intro T hT hU
    refine (h.lower T hT hU).trans ?_
    rw [image_comp, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_left' (k.lower _ (ht T hT hU) (hs T hU)) _
  intro T hT hU
  rw [image_comp, ENNReal.coe_mul, mul_comm (r:ℝ≥0∞),mul_assoc]
  exact (k.upper _ (ht T hT hU) (hs T hU)).trans (mul_le_mul_left' (h.upper T hT hU) _)

theorem Compare.both [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (h : Compare μ U F r) (k : Compare μ U G r) (hu : MeasurableSet U)
    (hc : ContinuousOn F U) (hd : ContinuousOn G U) (hi : InjOn F U)
    (hD : Disjoint (F '' U) (G '' U)) :
    Pull (μ.restrict U) F r ∧ Pull (μ.restrict U) G r ∧ Lift (μ.restrict U) F G r := by
  have hf := hc.aemeasurable (μ:=μ) hu
  have hh := h.map hu hc
  refine ⟨pull_of_map hf hh.1,pull_of_map (hd.aemeasurable hu) (k.map hu hd).1,
    lift_of_map hf hu ?_ hD hh.2⟩
  letI := hu.standardBorel
  exact (continuousOn_iff_continuous_restrict.mp hc).measurable.measurableEmbedding
    (injOn_iff_injective.mp hi)

theorem compare_of_integral {S : Set E} {D : E → E} {d : E → ℝ}
    (hm : ∀ T : Set E, MeasurableSet T → T ⊆ S →
      volume (D '' T) = ∫⁻ x in T, ENNReal.ofReal (d x))
    (h : ∀ x ∈ S, d x ≤ r ∧ 1 ≤ r*d x) : Compare volume S D r := by
  constructor
  · intro T ht hs
    rw [hm T ht hs]
    have hh : (∫⁻ _ in T, (1:ℝ≥0∞)) ≤
        ∫⁻ x in T, (r:ℝ≥0∞)*ENNReal.ofReal (d x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ht] with x hx
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        using ENNReal.ofReal_le_ofReal (h x (hs hx)).2
    rw [setLIntegral_const,one_mul,lintegral_const_mul' _ _ (by simp)] at hh
    exact hh
  intro T ht hs
  rw [hm T ht hs,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem ht] with x hx
  exact (ENNReal.ofReal_le_ofReal (h x (hs hx)).1).trans_eq ENNReal.ofReal_coe_nnreal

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

theorem positive_bounds {T : Type*} {l : Filter T} {d : T → ℝ} {a : ℝ}
    (hd : Tendsto d l (𝓝 a)) (ha : 0 < a) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ x in l, d x ≤ r ∧ 1 ≤ r*d x := by
  let R := a+1+2/a
  have hR : 0 < R := by unfold R; positivity
  refine ⟨⟨R,hR.le⟩,hR,?_⟩
  have hk : a < R := by unfold R; linarith [show 0 < 2/a by positivity]
  have hh : 1 < R*a := by
    unfold R
    rw [add_mul,div_mul_cancel₀ _ ha.ne']; nlinarith
  filter_upwards [hd.eventually (gt_mem_nhds hk),
    (hd.const_mul R).eventually (lt_mem_nhds hh)] with x hx hy
  exact ⟨le_of_lt hx,le_of_lt hy⟩

theorem smooth_compare {B : E → E} {z : E} (hc : ContDiffAt ℝ 3 B z)
    (hi : Function.Injective (fderiv ℝ B z)) :
    ∃ (r : ℝ≥0) (V : Set E), 0 < r ∧ V ∈ 𝓝 z ∧ ContinuousOn B V ∧
      InjOn B V ∧ Compare volume V B r := by
  let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ B z).toLinearMap hi
  have h : HasStrictFDerivAt B L.toContinuousLinearEquiv.toContinuousLinearMap z :=
    hc.hasStrictFDerivAt (by norm_num)
  let e := h.toOpenPartialHomeomorph B
  have he : z ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have hd : ContinuousAt (fun x => |(fderiv ℝ B x).det|) z :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hc.fderiv_right (m:=2) (by norm_num)).continuousAt).abs
  obtain ⟨r,hr,hs⟩ := positive_bounds hd (abs_pos.mpr L.isUnit_det'.ne_zero)
  let U := {x | ContDiffAt ℝ 3 B x ∧
    |(fderiv ℝ B x).det| ≤ r ∧ 1 ≤ (r:ℝ) * |(fderiv ℝ B x).det|}
  have hu : U ∈ 𝓝 z := (hc.eventually (by simp)).and hs
  let V := e.source ∩ U
  have hin : InjOn B V := e.injOn.mono inter_subset_left
  refine ⟨r,V,hr,inter_mem (e.open_source.mem_nhds he) hu,
    e.continuousOn.mono inter_subset_left,hin,compare_of_integral
      (d:=fun x => |(fderiv ℝ B x).det|) ?_ (fun _ hx => hx.2.2)⟩
  intro T ht hT
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (f':=fderiv ℝ B) ht
    (fun x hx => ((hT hx).2.1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (hin.mono hT) (fun _ => 1)
  simpa using hh

end BoundaryArea.Flat
end
