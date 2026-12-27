import BoundaryArea.GeoSpray

/-! 局部 Lipschitz 向量场的短时解。反射过边界的向量场可以只具备 Lipschitz 正则性。 -/
noncomputable section
open Set Filter Metric Topology
open scoped NNReal ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem picard_local {f : E → E} {x : E} {s : Set E} {K : ℝ≥0}
    (hs : s ∈ 𝓝 x) (hl : LipschitzOnWith K f s) :
    ∃ q : ℝ → E, q 0 = x ∧ ∀ᶠ t in 𝓝 0, HasDerivAt q (f (q t)) t := by
  let L : ℝ≥0 := ‖f x‖₊ + 1
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  have ht := (hl.continuousOn.continuousAt hs).norm
  have hb : ∀ᶠ y in 𝓝 x, ‖f y‖ < (L:ℝ) :=
    ht.eventually (eventually_lt_nhds (by simp [L]))
  obtain ⟨a,ha,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (Filter.eventually_iff.mp hb))
  let r : ℝ≥0 := ⟨a/2,(half_pos ha).le⟩
  let δ := (r:ℝ) / (L:ℝ)
  have hr : 0 < (r:ℝ) := half_pos ha
  have hδ := div_pos hr hL
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have hz : closedBall x r ⊆ s ∩ {y | ‖f y‖ < (L:ℝ)} :=
    (closedBall_subset_ball (half_lt_self ha)).trans hU
  have hp : IsPicardLindelof (fun _ => f) (tmin := -δ) (tmax := δ)
      ⟨0,Ioo_subset_Icc_self h₀⟩ x r 0 L K := by
    constructor
    · exact fun _ _ => hl.mono (hz.trans inter_subset_left)
    · exact fun _ _ => continuousOn_const
    · exact fun _ _ _ hy => (hz hy).2.le
    · simp only [sub_zero,zero_sub,neg_neg,max_self,NNReal.coe_zero]
      exact le_of_eq (mul_div_cancel₀ _ hL.ne')
  obtain ⟨q,hq,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self le_rfl)
  refine ⟨q,hq,?_⟩
  filter_upwards [Ioo_mem_nhds h₀.1 h₀.2] with t ht
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end BoundaryArea.LC
