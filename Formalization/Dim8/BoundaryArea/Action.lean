import BoundaryArea.MetricSplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! 由内蕴距离的定义得到加上时长一半的能量下界。只在开区间内比较速度。 -/
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped Manifold ENNReal
namespace BoundaryArea.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

def Represents (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (a b : ℝ) (γ : ℝ → M) (f : ℝ → ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) ∧
    ∀ t ∈ Ioo a b, f t = (1 + ‖mfderiv 𝓘(ℝ) I γ t 1‖^2)/2

theorem action_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hc : Continuous f) {γ : ℝ → M}
    (h : Represents I a b γ f) : dist (γ a) (γ b) ≤ ∫ t in a..b, f t := by
  have hi : IntegrableOn f (Ioo a b) volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change 0 ≤ f t
    rw [h.2 t ht]
    positivity
  rw [intervalIntegral.integral_of_le hab,restrict_Ioc_eq_restrict_Icc,← restrict_Ioo_eq_restrict_Icc]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn)).mp
  rw [← edist_dist,IsRiemannianManifold.out (I := I),ofReal_integral_eq_lintegral_ofReal hi hn]
  apply le_trans (riemannianEDist_le_pathELength h.1 rfl rfl hab)
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← ofReal_norm_eq_enorm,h.2 t ht]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [sq_nonneg (‖mfderiv 𝓘(ℝ) I γ t 1‖-1)]

end BoundaryArea.Intrinsic
