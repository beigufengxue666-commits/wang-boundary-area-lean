import BoundaryArea.LaunchRegular
import BoundaryArea.MatrixGerm

/-! 实现径向比较使用的 Variation，证明充分小正时间内的非共轭性。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {m : ℕ} {x v : E} {e : Fin m → E} {F : Fin m → ℝ → E} {Φ : (E × E) × ℝ → E × E}


theorem short_det {L : ℝ} (r : Variation m L) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → 0 < (r.J t).det := by
  have h : 0 < (r.A 0).det := by rw [r.initial,det_one]; exact zero_lt_one
  filter_upwards [(r.first 0).det_rows.continuousAt.eventually (Ioi_mem_nhds h)] with t ht
  intro hp
  rw [r.jac,det_smul]
  exact mul_pos (pow_pos hp _) ht

namespace Launched
variable [FiniteDimensional ℝ E] (d : Launched g Φ x v e F)
include d

theorem variation (hd : Module.finrank ℝ E = m+1) (hg : ContDiffAt ℝ 3 g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ r : Variation m L,
      r.K = variationK g Φ x v F ∧ EqOn r.J (variationJ g Φ x v e F) (Icc 0 L) ∧
      EqOn r.V (variationV g Φ x v e F) (Icc 0 L) ∧ ∀ s ∈ Ioc 0 L, 0 < (r.J s).det := by
  obtain ⟨ε,hε,h⟩ := matrix_germ d.zero d.speed (d.matrix_derivatives hd) (d.k_smooth hg) (d.w_smooth hg)
  obtain ⟨r,_,he,_⟩ := h ε ⟨hε,le_rfl⟩
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff_ball.mp (short_det r)
  refine ⟨min ε (a/2),lt_min hε (half_pos ha),?_⟩
  intro L hL
  obtain ⟨k,hk,hj,hv⟩ := h L ⟨hL.1,hL.2.trans (min_le_left _ _)⟩
  refine ⟨k,hk,hj,hv,?_⟩
  intro t ht
  rw [hj (Ioc_subset_Icc_self ht),← he (show t ∈ Icc 0 ε from
    ⟨ht.1.le,ht.2.trans (hL.2.trans (min_le_left _ _))⟩)]
  apply hh t _ ht.1
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht.1]
  exact lt_of_le_of_lt (ht.2.trans (hL.2.trans (min_le_right _ _))) (half_lt_self ha)

end Launched
end BoundaryArea.LC
