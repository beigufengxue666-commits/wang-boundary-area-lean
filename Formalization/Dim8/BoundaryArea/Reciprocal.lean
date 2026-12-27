import BoundaryArea.InverseWeight

/-! 两个测度间的换元仅要求可测权 w。等号时把任意满测性质拉回到源。 -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BoundaryArea.MetricVolume
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {σ : Measure X} {μ : Measure Y} [IsFiniteMeasure σ]
    {F : X → Y} {w : X → ℝ} {R : Set X} {q : Y → ℝ}

theorem reciprocal (hf : Measurable F) (hw : Measurable w) (hz : ∀ x ∉ R, w x = 0)
    (hp : ∀ x ∈ R, 0 < w x)
    (he : μ = Measure.map F (σ.withDensity (fun x => ENNReal.ofReal (w x))))
    (hq : Measurable q) (hi : ∀ x ∈ R, q (F x) = 2 / w x) :
    Integrable q μ ∧ (∫ y, q y ∂μ) ≤ 2 * σ.real univ ∧
    ((∫ y, q y ∂μ) = 2 * σ.real univ →
      ∀ A : Y → Prop, (∀ᵐ y ∂μ, A y) → ∀ᵐ x ∂σ, x ∈ R ∧ A (F x)) := by
  let W := fun x => ENNReal.ofReal (w x)
  let g := fun x => q (F x) * (W x).toReal
  have hW : Measurable W := hw.ennreal_ofReal
  have hfin : ∀ᵐ x ∂σ, W x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h (x : X) : 0 ≤ g x ∧ g x ≤ 2 ∧ (g x = 2 → x ∈ R) := by
    by_cases hx : x ∈ R
    · have hg : g x = 2 := by
        unfold g W
        rw [hi x hx,ENNReal.toReal_ofReal (hp x hx).le,div_mul_cancel₀ _ (hp x hx).ne']
      exact ⟨by rw [hg]; norm_num,hg.le,fun _ => hx⟩
    · simp [g,W,hz x hx]
  have hu : Integrable (fun _ : X => (2:ℝ)) σ := integrable_const _
  have hl : g ≤ᵐ[σ] fun _ => 2 := Eventually.of_forall fun x => (h x).2.1
  have hg : Integrable g σ := by
    refine hu.mono' ((hq.comp hf).mul hW.ennreal_toReal).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      change ‖g x‖ ≤ 2
      rw [Real.norm_of_nonneg (h x).1]
      exact (h x).2.1
  have hj : Integrable q μ := by
    rw [he,integrable_map_measure hq.aestronglyMeasurable hf.aemeasurable]
    exact (integrable_withDensity_iff hW hfin).mpr hg
  have ht : (∫ y, q y ∂μ) = ∫ x, g x ∂σ := by
    rw [he,integral_map hf.aemeasurable hq.aestronglyMeasurable]
    change (∫ x, q (F x) ∂σ.withDensity W) = _
    rw [integral_withDensity_eq_integral_toReal_smul hW hfin]
    simp only [g,smul_eq_mul,mul_comm]
  have hc : (∫ _ : X, (2:ℝ) ∂σ) = 2 * σ.real univ := by
    rw [integral_const,smul_eq_mul,mul_comm]
  rw [ht,← hc]
  refine ⟨hj,integral_mono_ae hg hu hl,fun h₂ A ha => ?_⟩
  rw [he] at ha
  have ha' := (ae_withDensity_iff (p:=fun x => A (F x)) hW).mp (ae_of_ae_map hf.aemeasurable ha)
  filter_upwards [(integral_eq_iff_of_ae_le hg hu hl).mp h₂,ha'] with x hx hx'
  have hr := (h x).2.2 hx
  exact ⟨hr,hx' (ENNReal.ofReal_ne_zero_iff.mpr (hp x hr))⟩

end BoundaryArea.MetricVolume
