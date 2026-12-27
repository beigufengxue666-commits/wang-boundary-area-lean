import BoundaryArea.ChartRatio
import BoundaryArea.LocalCompare

/-! # 内蕴 Hausdorff 面积的换元
在正则点以正交坐标比较两边的距离，误差趋于零。无须假定任一坐标密度公式。 -/
noncomputable section
open Set MeasureTheory Filter Topology Metric Module Function
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {R : Set X} {F : X → Y} {w : X → ℝ≥0∞} {m : ℕ}

/-- R 是保留的正则点集。只在 R 内做局部比较。 -/
structure Change (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Y) (w : X → ℝ≥0∞) (R : Set X) : Prop where
  domain : MeasurableSet R
  zero : ∀ x ∉ R, w x = 0
  localForm : ∀ K : ℝ≥0, 1 < K → ∀ z ∈ F '' R,
    ∃ V ∈ 𝓝 z, V ⊆ F '' R ∧ ∃ (P : X → E) (L : E →L[ℝ] E),
      Between K (F ⁻¹' V ∩ R) P id ∧ Between K (F ⁻¹' V ∩ R) F (L ∘ P) ∧
      ∀ x ∈ F ⁻¹' V ∩ R, ENNReal.ofReal |L.det| ≤ (K:ℝ≥0∞) * w x ∧
        w x ≤ (K:ℝ≥0∞) * ENNReal.ofReal |L.det|

variable (h : Change E F w R) (he : finrank ℝ E = m) (hf : Measurable F) (hw : Measurable w)

include h hw in
omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Change.active : ∀ᵐ x ∂(μH[(m:ℝ)] : Measure X).withDensity w, x ∈ R := by
  refine (ae_withDensity_iff hw).mpr (Eventually.of_forall fun x hx => ?_)
  exact of_not_not (fun hn => hx (h.zero x hn))

include h he hf hw in
theorem Change.local_ratio (K : ℝ≥0) (hk : 1 < K) (y : Y) (hy : y ∈ F '' R) :
    let C := (K:ℝ≥0∞)^(m+m+1)
    let ν := Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w)
    ∃ V ∈ 𝓝 y, ∀ s, MeasurableSet s → s ⊆ V →
      μH[(m:ℝ)] s ≤ C * ν s ∧ ν s ≤ C * μH[(m:ℝ)] s := by
  obtain ⟨V,hV,hR,P,L,h₁,h₂,h₃⟩ := h.localForm K hk y hy
  refine ⟨V,hV,?_⟩
  intro s hs hsub
  let t := F ⁻¹' s ∩ R
  have ht : t ⊆ F ⁻¹' V ∩ R := inter_subset_inter (preimage_mono hsub) (Subset.refl _)
  have hi : F '' t = s := by
    rw [show t = R ∩ F ⁻¹' s from inter_comm _ _,image_inter_preimage]
    exact inter_eq_right.mpr (hsub.trans hR)
  have hr := ratio he P L ((hf hs).inter h.domain)
    (fun x hx y hy => h₁ x (ht hx) y (ht hy))
    (fun x hx y hy => h₂ x (ht hx) y (ht hy))
    (fun x hx => h₃ x (ht hx))
  have hs' : ((μH[(m:ℝ)] : Measure X).withDensity w) t =
      Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w) s := by
    rw [Measure.map_apply hf hs]
    exact measure_congr (by
      filter_upwards [h.active (m:=m) hw] with x hx
      exact propext (and_iff_left hx))
  dsimp only at hr ⊢
  unfold t at hi hs'
  rwa [hi,hs'] at hr

include h he hf hw in
theorem Change.formula [SecondCountableTopology Y] (hg : ∀ᵐ y ∂μH[(m:ℝ)], y ∈ F '' R) :
    μH[(m:ℝ)] = Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w) := by
  have ha : ∀ᵐ y ∂Measure.map F ((μH[(m:ℝ)] : Measure X).withDensity w), y ∈ F '' R :=
    by
      have hop : IsOpen (F '' R) := isOpen_iff_mem_nhds.mpr fun y hy =>
        let ⟨_,hn,hs,_⟩ := h.localForm 2 (by norm_num) y hy
        mem_of_superset hn hs
      exact (ae_map_iff hf.aemeasurable hop.measurableSet).mpr
        ((h.active (m:=m) hw).mono fun _ hx => mem_image_of_mem F hx)
  ext s hs
  apply le_antisymm
  · apply limit (m+m+1)
    intro K hk
    refine local_le ?_ hg s hs
    intro y hy
    obtain ⟨V,hV,hc⟩ := h.local_ratio he hf hw K hk y hy
    exact ⟨V,hV,fun t ht hu => (hc t ht hu).1⟩
  · apply limit (m+m+1)
    intro K hk
    refine local_le ?_ ha s hs
    intro y hy
    obtain ⟨V,hV,hc⟩ := h.local_ratio he hf hw K hk y hy
    exact ⟨V,hV,fun t ht hu => (hc t ht hu).2⟩

end BoundaryArea.MetricVolume
