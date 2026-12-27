import BoundaryArea.LaunchColumn

/-! 矩阵初值问题的两个微分等式均从角向变分直接导出。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {m : ℕ} {x v : E} {e : Fin m → E} {F : Fin m → ℝ → E} {Φ : (E × E) × ℝ → E × E}

namespace Launched
variable (d : Launched g Φ x v e F)
include d

variable [FiniteDimensional ℝ E]

theorem matrix_derivatives (hd : Module.finrank ℝ E = m+1) :
    let J := variationJ g Φ x v e F
    let V := variationV g Φ x v e F
    let K := variationK g Φ x v F
    ∀ᶠ t in 𝓝 (0:ℝ), MD J (V t) t ∧ MD V (-(K t * J t)) t ∧ (K t)ᵀ = K t := by
  dsimp only
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hg : MetricAt g (track Φ x v 0) := by rw [d.origin]; exact d.metric
  have hm := (track_geo d.regular).self_of_nhds.1.continuousAt.eventually hg.eventually
  have hj := eventually_all.mpr (fun j => ht.eventually ((d.angular j).jacobi_equation d.metric))
  have hc := eventually_all.mpr (fun j => ht.eventually ((d.angular j).smooth.eventually (by simp)))
  have hf := eventually_all.mpr (fun j => eventually_all.mpr (d.parallel_at j))
  filter_upwards [hm,hj,hc,hf,eventually_all.mpr d.time,eventually_all.mpr (d.expand hd)]
    with t hm hj hc hp hv he
  refine ⟨?_,?_,sectionMatrix_symm hm _ _⟩
  · intro i j
    have hh : MetricAt g (shoot Φ x v (e j) (0,t)) := by rw [d.center]; exact hm
    have h := parallel_pairing hh ((hc j).differentiableAt (by norm_num))
      ((partialD_two varDir (hc j)).differentiableAt (by norm_num)) (hp j i).1 (hp j i).2
    simpa only [d.center,variationJ,variationV] using h
  · intro i j
    have hh : MetricAt g (shoot Φ x v (e j) (0,t)) := by rw [d.center]; exact hm
    have h := parallel_pairing hh ((hc j).differentiableAt (by norm_num))
      ((nabla_diff hh ((hc j).of_le (by norm_num)) (partialD_two varDir (hc j)) timeDir).differentiableAt le_rfl)
      (hp j i).1 (hp j i).2
    have hh' := eq_neg_of_add_eq_zero_left (hj j)
    simp only [hh',he j,hv j,d.center,map_neg,ContinuousLinearMap.neg_apply,radial_coordinate] at h
    exact h

end Launched
end BoundaryArea.LC
