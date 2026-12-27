import BoundaryArea.GeoUnique

/-! 从固定初段出发的内点测地线延拓。终点可以仍在局部解的开区间中。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {ι : Type*} {S : ι → ℝ → M} {z : ι}

structure Arc (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    {ι : Type*} (S : ι → ℝ → M) (z : ι) (γ : ℝ → M) (a : ℝ) : Prop where
  pos : 0 < a
  start : γ =ᶠ[𝓝[≥] (0:ℝ)] S z
  cont : ContinuousOn γ (Icc 0 a)
  smooth : ∀ t ∈ Ioc 0 a, RegularGeo I γ t

theorem Arc.extend (h : Arc I S z γ a) (hab : a ≤ b) (he : γ =ᶠ[𝓝 a] η)
    (hr : ∀ t ∈ Icc a b, RegularGeo I η t) :
    ∃ σ, Arc I S z σ b ∧ ∀ t ∈ Icc a b, σ =ᶠ[𝓝 t] η := by
  let σ := fun s => if s < a then γ s else η s
  have hl {t : ℝ} (ht : t < a) : σ =ᶠ[𝓝 t] γ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact if_pos hs
  have hu {t : ℝ} (ht : a ≤ t) : σ =ᶠ[𝓝 t] η := by
    rcases ht.eq_or_lt with e|e
    · subst t
      filter_upwards [he] with s hs
      simp only [σ,hs,ite_self]
    filter_upwards [Ioi_mem_nhds e] with s hs
    exact if_neg (not_lt.mpr (le_of_lt hs))
  refine ⟨σ,⟨h.pos.trans_le hab,((hl h.pos).filter_mono nhdsWithin_le_nhds).trans h.start,?_,?_⟩,
    fun _ ht => hu ht.1⟩
  · intro s hs
    rcases lt_or_ge s a with e|e
    · have hh : ContinuousWithinAt γ (Icc 0 b) s :=
        (h.cont s ⟨hs.1,e.le⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e)]
            with u h₁ h₂
          exact ⟨h₁.1,le_of_lt h₂⟩)
      exact hh.congr_of_eventuallyEq ((hl e).filter_mono nhdsWithin_le_nhds) (hl e).eq_of_nhds
    · exact ((hr _ ⟨e,hs.2⟩).1.congr (hu e).symm).continuousWithinAt
  · intro s hs
    rcases lt_or_ge s a with e|e
    · exact (h.smooth _ ⟨hs.1,e.le⟩).congr (hl e)
    · exact (hr _ ⟨e,hs.2⟩).congr (hu e)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Arc.match_on (h : Arc I S z γ a) (hd : ContinuousOn η (Icc 0 a))
    (he : η =ᶠ[𝓝[≥] (0:ℝ)] S z) (hr : ∀ t ∈ Ioo 0 a, RegularGeo I η t) :
    EqOn γ η (Icc 0 a) :=
  propagate_eq h.cont hd (h.start.trans he.symm)
    (fun s hs => (h.smooth s (Ioo_subset_Ioc_self hs)).unique (hr s hs))

theorem Arc.unique (h : Arc I S z γ a) (k : Arc I S z η a) : γ a = η a :=
  h.match_on k.cont k.start (fun s hs => k.smooth s (Ioo_subset_Ioc_self hs))
    (right_mem_Icc.mpr h.pos.le)

end BoundaryArea.LC
