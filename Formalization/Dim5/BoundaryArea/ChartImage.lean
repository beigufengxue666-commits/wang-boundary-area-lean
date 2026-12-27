import BoundaryArea.ChangeOfArea

/-! 换元到单张图的像，不要求像在目标中满测。 -/
noncomputable section
open Set MeasureTheory Metric Filter Function Topology Module
open scoped NNReal ENNReal
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {R : Set X} {F : X → Y} {w : X → ℝ≥0∞} {m : ℕ}

theorem Change.image (h : Change E F w R) (he : finrank ℝ E = m)
    (hf : Measurable F) (hw : Measurable w) :
    (μH[(m:ℝ)]).restrict (F '' R) = Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w) := by
  have hop : IsOpen (F '' R) := isOpen_iff_mem_nhds.mpr fun y hy =>
    let ⟨_,hn,hs,_⟩ := h.localForm 2 (by norm_num) y hy
    mem_of_superset hn hs
  have ha : ∀ᵐ y ∂Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w), y ∈ F '' R :=
    by
      exact (ae_map_iff hf.aemeasurable hop.measurableSet).mpr
        ((h.active (m:=m) hw).mono fun _ hx => mem_image_of_mem F hx)
  have hg : ∀ᵐ y ∂(μH[(m:ℝ)]).restrict (F '' R), y ∈ F '' R :=
    ae_restrict_mem hop.measurableSet
  ext s hs
  apply le_antisymm
  · apply limit (m+m+1)
    intro K hk
    refine local_le ?_ hg s hs
    intro y hy
    obtain ⟨V,hV,hc⟩ := h.local_ratio he hf hw K hk y hy
    exact ⟨V,hV,fun t ht hu => Measure.restrict_apply_le _ _ |>.trans (hc t ht hu).1⟩
  · apply limit (m+m+1)
    intro K hk
    refine local_le ?_ ha s hs
    intro y hy
    obtain ⟨V,hV,hc⟩ := h.local_ratio he hf hw K hk y hy
    refine ⟨V ∩ F '' R,inter_mem hV (hop.mem_nhds hy),?_⟩
    intro t ht hu
    rw [Measure.restrict_apply ht,inter_eq_left.mpr (hu.trans inter_subset_right)]
    exact (hc t ht (hu.trans inter_subset_left)).2

end BoundaryArea.MetricVolume
