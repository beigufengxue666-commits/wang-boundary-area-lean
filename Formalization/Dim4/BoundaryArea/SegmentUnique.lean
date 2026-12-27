import BoundaryArea.AgreeRight

/-! 从点上的延续唯一性到整条最短线的不分叉。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem segment_unique {η : ℝ → M} (h : UnitSegment γ L) (k : UnitSegment η L)
    (hi : MapsTo γ (Ioo 0 L) (I.interior M)) (he : γ =ᶠ[𝓝[≥] (0:ℝ)] η) :
    EqOn γ η (Icc 0 L) := by
  let S := {t | γ t = η t}
  have hc : IsClosed (S ∩ Icc 0 L) := by
    have hs : S = (fun t => dist (γ t) (η t)) ⁻¹' {(0:ℝ)} := by
      ext t; simp only [S,mem_setOf_eq,mem_preimage,mem_singleton_iff,dist_eq_zero]
    rw [inter_comm,hs]
    exact (continuous_dist.comp_continuousOn (h.cont.prodMk k.cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h₀ := he.eq_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 by simp)
  suffices hh : Icc 0 L ⊆ S from fun _ ht => hh ht
  apply hc.Icc_subset_of_forall_mem_nhdsWithin h₀
  rintro s ⟨hs,h₁,h₂⟩
  rcases h₁.eq_or_lt with he'|he'
  · subst s
    exact he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact agree_right h k ⟨he',h₂⟩ (hi ⟨he',h₂⟩) h₀ hs

end BoundaryArea.LC
