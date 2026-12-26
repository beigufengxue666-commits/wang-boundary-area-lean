import BoundaryArea.Growth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! 固定平滑截断。在距离小于 δ/2 时为零，在距离大于等于 3δ/2 时为一。 -/
noncomputable section
open Set Metric MeasureTheory Filter Topology Real
namespace BoundaryArea.Weak

def cut (δ r : ℝ) := smoothTransition (r/δ-1/2)
def cutD (δ r : ℝ) := deriv smoothTransition (r/δ-1/2) / δ

theorem cut_deriv (δ r : ℝ) : HasDerivAt (cut δ) (cutD δ r) r := by
  have hd : Differentiable ℝ smoothTransition :=
    (@smoothTransition.contDiff 1).differentiable le_rfl
  have h := (hd (r/δ-1/2)).hasDerivAt.comp r (((hasDerivAt_id' r).div_const δ).sub_const (1/2))
  simpa only [Function.comp_def,mul_one_div] using h

theorem cut_unit (δ r : ℝ) : cut δ r ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cut_zero {δ r : ℝ} (hδ : 0 < δ) (h : r < δ/2) :
    cut δ r = 0 ∧ cutD δ r = 0 := by
  have he : cut δ =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with x hx
    exact smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ hδ).mpr (by linarith)))
  exact ⟨he.eq_of_nhds,(cut_deriv δ r).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)⟩

theorem cut_one {δ r : ℝ} (hδ : 0 < δ) (h : 2*δ ≤ r) :
    cut δ r = 1 ∧ cutD δ r = 0 := by
  have he : cut δ =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (show 3*δ/2 < r by linarith)] with x hx
    apply smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le,le_div_iff₀ hδ]
    linarith
  exact ⟨he.eq_of_nhds,(cut_deriv δ r).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)⟩

theorem cut_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ δ > 0, ∀ r, |cutD δ r| ≤ A/δ := by
  have hc : Continuous (deriv smoothTransition) :=
    (@smoothTransition.contDiff 1).continuous_deriv le_rfl
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro δ hδ r
  by_cases h : r < δ/2
  · rw [(cut_zero hδ h).2,abs_zero]
    positivity
  by_cases h' : 2*δ ≤ r
  · rw [(cut_one hδ h').2,abs_zero]
    positivity
  have ht : r/δ-1/2 ∈ Icc (0:ℝ) 2 := by
    rw [mem_Icc,sub_nonneg,le_div_iff₀ hδ,sub_le_iff_le_add,div_le_iff₀ hδ]
    constructor <;> linarith
  rw [cutD,abs_div,abs_of_pos hδ]
  exact div_le_div_of_nonneg_right ((hA _ ht).trans (le_abs_self _)) hδ.le

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
theorem exhaust (p : S) {δ : ℕ → ℝ} (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ x ∂μH[((3:ℕ):ℝ)], Tendsto (fun n => cut (δ n) (dist x p)) atTop (𝓝 1) := by
  haveI := Measure.noAtoms_hausdorff (X:=S) (show (0:ℝ) < ((3:ℕ):ℝ) by norm_num)
  have hn : ∀ᵐ x ∂μH[((3:ℕ):ℝ)], x ≠ p := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos (dist_pos.mpr hx)))] with n h
  exact (cut_one (hp n) (by linarith only [h] : 2*δ n ≤ dist x p)).1.symm

end BoundaryArea.Weak
