import BoundaryArea.NormalDisk

/-! 对数坐标中的径向常微分方程，在闭区间端点只用连续性。 -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem log_linear {x : ℝ → E} {l : ℝ} (hl : 0 < l) (hc : ContinuousOn x (Icc 0 l))
    (hd : ∀ t ∈ Ioo 0 l, HasDerivAt x (t⁻¹ • x t) t) :
    ∀ t ∈ Icc 0 l, x t = (t/l) • x l := by
  let v := fun t : ℝ => t⁻¹ • x t
  have hv (t) (ht : t ∈ Ioo 0 l) : HasDerivAt v 0 t := by
    have h := ((hasDerivAt_id' t).fun_inv ht.1.ne').smul (hd t ht)
    have he : t⁻¹ • t⁻¹ • x t + (-1 / t^2) • x t = (0:E) := by
      rw [smul_smul,← add_smul,show t⁻¹*t⁻¹ + -1 / t^2 = 0 by
        rw [← mul_inv,← sq,neg_div,one_div,add_neg_cancel],zero_smul]
    rwa [he] at h
  let w := v (l/2)
  have hh : EqOn x (fun t => t • w) (Ioo 0 l) := by
    intro t ht
    have he : v t = w := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hv s hs).deriv) ht ⟨half_pos hl,half_lt_self hl⟩
    change x t = t • w
    rw [← he]
    exact (smul_inv_smul₀ ht.1.ne' (x t)).symm
  have ha (t) (ht : t ∈ Icc 0 l) : x t = t • w := by
    have h₀ : t ∈ closure (Ioo 0 l) := by rw [closure_Ioo hl.ne]; exact ht
    haveI := mem_closure_iff_nhdsWithin_neBot.mp h₀
    have hw : Continuous (fun s : ℝ => s • w) := continuous_id.smul continuous_const
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hc t ht).mono Ioo_subset_Icc_self) (hw.continuousWithinAt)
      (eventuallyEq_of_mem self_mem_nhdsWithin hh)
  intro t ht
  rw [ha t ht,ha l ⟨hl.le,le_rfl⟩,smul_smul (t/l) l w,div_mul_cancel₀ _ hl.ne']

end BoundaryArea.LC
