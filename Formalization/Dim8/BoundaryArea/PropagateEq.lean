import BoundaryArea.UnitSegment

/-! 用闭区间连续归纳，把左侧延续唯一性传到末端。 -/
noncomputable section
open Set Filter Topology
namespace BoundaryArea.LC
variable {M : Type*} [MetricSpace M] {γ η : ℝ → M} {a b : ℝ}

theorem propagate_eq (hc : ContinuousOn γ (Icc a b)) (hd : ContinuousOn η (Icc a b))
    (he : γ =ᶠ[𝓝[≥] a] η)
    (hs : ∀ t ∈ Ioo a b, γ =ᶠ[𝓝[≤] t] η → γ =ᶠ[𝓝 t] η) :
    EqOn γ η (Icc a b) := by
  let S := {s | γ s = η s}
  have hh : IsClosed (S ∩ Icc a b) := by
    have hu : S = (fun t => dist (γ t) (η t)) ⁻¹' {(0:ℝ)} := by
      ext t; simp only [S,mem_setOf_eq,mem_preimage,mem_singleton_iff,dist_eq_zero]
    rw [inter_comm,hu]
    exact (continuous_dist.comp_continuousOn (hc.prodMk hd)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have h₀ : a ∈ S := he.eq_of_nhdsWithin (by simp)
  suffices h : Icc a b ⊆ S from fun _ ht => h ht
  apply hh.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
  intro t ht h
  rcases ht.1.eq_or_lt with h'|h'
  · subst t
    exact he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hl : γ =ᶠ[𝓝[≤] t] η := by
    filter_upwards [Icc_mem_nhdsLE h'] with u hu
    exact h hu
  exact (hs t ⟨h',ht.2⟩ hl).filter_mono nhdsWithin_le_nhds

theorem left_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} {v w : E} {t : ℝ}
    (h : x =ᶠ[𝓝[≤] t] y) (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) : v = w := by
  have hd : HasDerivWithinAt x w (Iic t) t :=
    hy.hasDerivWithinAt.congr_of_eventuallyEq_of_mem h (by simp)
  exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hx.hasDerivWithinAt hd

end BoundaryArea.LC
