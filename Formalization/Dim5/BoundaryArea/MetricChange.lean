import BoundaryArea.StrictVolume

/-! 将微分和局部反演接到测度公式。权为正的点才要求坐标条件。 -/
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Y} {w : X → ℝ} {x : X} {R : Set X}

theorem weight_control {K : ℝ≥0} (hk : 1 < K) (hc : ContinuousAt w x) (hx : 0 < w x) :
    ∀ᶠ y in 𝓝 x, ENNReal.ofReal (w x) ≤ (K:ℝ≥0∞) * ENNReal.ofReal (w y) ∧
      ENNReal.ofReal (w y) ≤ (K:ℝ≥0∞) * ENNReal.ofReal (w x) := by
  have h : w x < (K:ℝ)*w x := lt_mul_of_one_lt_left hx hk
  filter_upwards [(hc.const_mul (K:ℝ)).eventually (lt_mem_nhds h),
    hc.eventually (gt_mem_nhds h)] with y hy hz
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ⟨ENNReal.ofReal_le_ofReal (le_of_lt hy), ENNReal.ofReal_le_ofReal (le_of_lt hz)⟩

/-- G 是在目标正交坐标中再以端点微分的逆作预合成所得的表示。 -/
structure Differential (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Y) (w : X → ℝ) (R : Set X) : Prop where
  op : IsOpen R
  zero : ∀ x ∉ R, w x = 0
  pos : ∀ x ∈ R, 0 < w x
  cw : ∀ x ∈ R, ContinuousAt w x
  cf : ∀ x ∈ R, ContinuousAt F x
  inj : InjOn F R
  maps : ∀ x ∈ R, ∀ U ∈ 𝓝 x, F '' U ∈ 𝓝 (F x)
  deriv : ∀ x ∈ R, ∃ (P : X → E) (Q : Y → E) (L : E →L[ℝ] E) (G : E → E),
    OrthogonalChart P x ∧ OrthogonalChart Q (F x) ∧
    (∀ᶠ y in 𝓝 x, Q (F y) = G (L (P y))) ∧
    HasStrictFDerivAt G (1 : E →L[ℝ] E) (L (P x)) ∧ |L.det| = w x

variable [MeasurableSpace X] [BorelSpace X]

theorem Differential.change (d : Differential E F w R) :
    Change E F (fun x => ENNReal.ofReal (w x)) R := by
  refine ⟨d.op.measurableSet,fun x hx => by simp [d.zero x hx],?_⟩
  rintro K hk _ ⟨x,hx,rfl⟩
  obtain ⟨P,Q,L,G,hp,hq,he,hg,hd⟩ := d.deriv x hx
  obtain ⟨U,hU,h₁,h₂⟩ := coordinate_bound hk hp hq (d.cf x hx) he hg
  let V := {y | ENNReal.ofReal (w x) ≤ (K:ℝ≥0∞) * ENNReal.ofReal (w y) ∧
      ENNReal.ofReal (w y) ≤ (K:ℝ≥0∞) * ENNReal.ofReal (w x)}
  have hn : V ∈ 𝓝 x := weight_control hk (d.cw x hx) (d.pos x hx)
  let A := (U ∩ V) ∩ R
  have ha : A ∈ 𝓝 x := inter_mem (inter_mem hU hn) (d.op.mem_nhds hx)
  have hi : F ⁻¹' (F '' A) ∩ R ⊆ A := by
    rintro y ⟨⟨z,hz,he'⟩,hy⟩
    exact (d.inj hz.2 hy he') ▸ hz
  refine ⟨F '' A,d.maps x hx A ha,image_mono inter_subset_right,P,L,
    fun _ hu _ hv => h₁ _ (hi hu).1.1 _ (hi hv).1.1,
    fun _ hu _ hv => h₂ _ (hi hu).1.1 _ (hi hv).1.1,?_⟩
  intro y hy
  rw [hd]
  exact (hi hy).1.2

theorem Differential.restricted [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (d : Differential E F w R) (he : finrank ℝ E = m)
    (hf : Measurable F) (hw : Measurable w)
    {A : Set X} (ha : MeasurableSet A) (hs : R ⊆ A) (hg : ∀ᵐ y ∂μH[(m:ℝ)], y ∈ F '' R) :
    μH[(m:ℝ)] = Measure.map F (((μH[(m:ℝ)]).restrict A).withDensity
      (fun x => ENNReal.ofReal (w x))) := by
  have hm := d.change.active (m:=m) hw.ennreal_ofReal
  have hA := hm.mono fun _ h => hs h
  rw [← restrict_withDensity ha,Measure.restrict_eq_self_of_ae_mem hA]
  exact d.change.formula he hf hw.ennreal_ofReal hg

end BoundaryArea.MetricVolume
