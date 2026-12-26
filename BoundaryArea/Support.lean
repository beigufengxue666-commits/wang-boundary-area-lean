import BoundaryArea.Rigidity
import BoundaryArea.Hemisphere

/-! # 从 Haar 球面测度直接验证半球支撑条件 -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Pointwise ENNReal
namespace BoundaryArea.Angle
open Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (l : E →L[ℝ] ℝ) {c : E}

theorem hemi_support (hl : ∀ x, l x = inner ℝ x c) :
    Supports (ν.toSphere.restrict (hemi l)) (fun u => (u:E)) c := by
  intro θ hθ hi ε hε
  let B : Set (UnitDir E) := {u | dist θ (u:E) < ε}
  have hb : MeasurableSet B :=
    (isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const).measurableSet
  rw [Measure.restrict_apply hb, ν.toSphere_apply' (hb.inter (hemi_open l).measurableSet)]
  have hn : θ ≠ 0 := norm_ne_zero_iff.mp (hθ.symm ▸ one_ne_zero)
  haveI : Nontrivial E := ⟨θ,0,hn⟩
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  refine ENNReal.mul_pos_iff.mpr ⟨by exact_mod_cast hd, ?_⟩
  let x := (1/2:ℝ) • θ
  have hx : ‖x‖ = 1/2 := by
    simp [x,norm_smul,hθ]
  let g : E → E := fun y => ‖y‖⁻¹ • y
  have hg : g x = θ := by
    unfold g
    rw [hx]
    exact inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0) θ
  have hcg : ContinuousAt g x :=
    (continuousAt_id.norm.inv₀ (by change ‖x‖ ≠ 0; rw [hx]; norm_num)).smul continuousAt_id
  have hdg : ∀ᶠ y in 𝓝 x, dist θ (g y) < ε :=
    (continuousAt_const.dist hcg).eventually (gt_mem_nhds (by rwa [hg,dist_self]))
  have hlg : ∀ᶠ y in 𝓝 x, 0 < l (g y) :=
    (l.continuous.continuousAt.comp hcg).eventually (lt_mem_nhds (by change 0 < l (g x); rw [hg,hl]; exact hi))
  have hg' : ∀ᶠ y in 𝓝 x, ‖y‖ ∈ Ioo (0:ℝ) 1 :=
    continuous_norm.continuousAt.eventually (Ioo_mem_nhds (show 0 < ‖x‖ by rw [hx]; norm_num)
      (show ‖x‖ < 1 by rw [hx]; norm_num))
  apply Measure.measure_pos_of_mem_nhds ν (x := x)
  apply eventually_mem_set.mp
  filter_upwards [hdg,hlg,hg'] with y h₁ h₂ h₃
  have hu : g y ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₃.1),inv_mul_cancel₀ h₃.1.ne']
  exact ⟨‖y‖,h₃,g y,⟨⟨g y,hu⟩,⟨h₁,h₂⟩,rfl⟩,smul_inv_smul₀ h₃.1.ne' y⟩

end BoundaryArea.Angle
