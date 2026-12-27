import BoundaryArea.Overlap

/-! 局部测度不等式到全局测度不等式。控制两边时不要求覆盖族有限。 -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace BoundaryArea.MetricVolume
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {V : Set X}

theorem local_le {C : ℝ≥0∞} (h : ∀ x ∈ V, ∃ U ∈ 𝓝 x,
    ∀ t, MeasurableSet t → t ⊆ U → μ t ≤ C * ν t)
    (hg : ∀ᵐ x ∂μ, x ∈ V) (s : Set X) (hs : MeasurableSet s) : μ s ≤ C * ν s := by
  choose U hu hl using (fun x : V => h x x.property)
  let W := fun x : V => interior (U x)
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable W (fun _ => isOpen_interior)
  have hfull : ∀ᵐ x ∂μ, x ∈ ⋃ i ∈ T, W i := by
    rw [hcov]
    filter_upwards [hg] with x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
  rcases T.eq_empty_or_nonempty with he|hn
  · rw [he] at hfull
    have hm := Measure.restrict_eq_self_of_ae_mem hfull
    simp at hm
    rw [← hm]
    simp
  obtain ⟨f,hf⟩ := hT.exists_eq_range hn
  rw [hf,biUnion_range] at hfull
  let A := fun n => s ∩ disjointed (fun i => W (f i)) n
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun _ _ hij => (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hm : ∀ n, MeasurableSet (A n) := fun n =>
    hs.inter (MeasurableSet.disjointed (fun _ => isOpen_interior.measurableSet) n)
  have he : (⋃ i, A i) = s ∩ ⋃ i, W (f i) := by
    unfold A
    rw [← inter_iUnion,iUnion_disjointed]
  have heq : μ s = μ (⋃ i, A i) := by
    rw [he,← Measure.restrict_apply hs,Measure.restrict_eq_self_of_ae_mem hfull]
  rw [heq,measure_iUnion hd hm]
  calc
    _ ≤ ∑' i, C * ν (A i) := ENNReal.tsum_le_tsum fun i =>
      hl (f i) _ (hm i) (inter_subset_right.trans ((disjointed_subset _ i).trans interior_subset))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left,← measure_iUnion hd hm,he]
      exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (zero_le _)

end BoundaryArea.MetricVolume
