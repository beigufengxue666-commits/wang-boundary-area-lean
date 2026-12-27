import BoundaryArea.Law

/-! # 用极角坐标实现内向方向空间 -/
noncomputable section
open MeasureTheory Set
namespace BoundaryArea.Angle

def latitude (ρ : ℝ → ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun z => ENNReal.ofReal (ρ z))

variable {ρ : ℝ → ℝ}

theorem latitude_finite (hc : Continuous ρ) : IsFiniteMeasure (latitude ρ) := by
  have hi : Integrable ρ (volume.restrict (Ioc (0:ℝ) 1)) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun z => ‖ρ z‖) :=
    Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hh := (hasFiniteIntegral_iff_ofReal hn).mp hi.norm.hasFiniteIntegral
  refine isFiniteMeasure_withDensity (lt_of_le_of_lt (lintegral_mono ?_) hh).ne
  exact fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact le_abs_self _)

theorem latitude_law {B : Type*} [MeasurableSpace B] (β : Measure B) [IsFiniteMeasure β]
    (hc : Continuous ρ) (hp : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ z) :
    Cosine (β.prod (latitude ρ)) Prod.snd ρ := by
  haveI := latitude_finite hc
  refine ⟨measurable_snd, ?_, β.real univ, ?_⟩
  · apply Measure.quasiMeasurePreserving_snd.ae (p := fun z => z ∈ Ioc (0 : ℝ) 1)
    unfold latitude
    rw [ae_withDensity_iff hc.measurable.ennreal_ofReal]
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hz _ => hz)
  · intro f _
    rw [integral_fun_snd, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    unfold latitude
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [ENNReal.toReal_ofReal (hp z hz), smul_eq_mul, mul_comm]

theorem coordinate4 {B : Type*} [MeasurableSpace B] (β : Measure B) [IsFiniteMeasure β] :
    Cosine (β.prod (latitude ρ4)) Prod.snd ρ4 := by
  refine latitude_law β (by unfold ρ4; fun_prop) ?_
  intro z hz
  unfold ρ4
  nlinarith [hz.1,hz.2]

theorem coordinate6 {B : Type*} [MeasurableSpace B] (β : Measure B) [IsFiniteMeasure β] :
    Cosine (β.prod (latitude ρ6)) Prod.snd ρ6 :=
  latitude_law β (by unfold ρ6; fun_prop) (fun _ _ => sq_nonneg _)

theorem coordinate7 {B : Type*} [MeasurableSpace B] (β : Measure B) [IsFiniteMeasure β] :
    Cosine (β.prod (latitude ρ7)) Prod.snd ρ7 :=
  latitude_law β (by unfold ρ7; fun_prop)
    (fun _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

end BoundaryArea.Angle
