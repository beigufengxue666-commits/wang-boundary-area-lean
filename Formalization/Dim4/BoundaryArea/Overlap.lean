import BoundaryArea.ExitAtlas

/-! 端点图可以任意重叠。由第二可数性拼接，并只在权非零的方向要求源图和目标图相符。 -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal
namespace BoundaryArea.Atlas
variable {S U ι E : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    {X : U → S} {w : U → ℝ≥0∞} {σ : Measure U} {μ : Measure S}

omit [BorelSpace S] in
theorem glue_open {μ₁ μ₂ : Measure S} (V : ι → Set S) (hop : ∀ j, IsOpen (V j))
    (hl : ∀ j, μ₁.restrict (V j) = μ₂.restrict (V j))
    (h₁ : ∀ᵐ x ∂μ₁, x ∈ ⋃ j, V j) (h₂ : ∀ᵐ x ∂μ₂, x ∈ ⋃ j, V j) :
    μ₁ = μ₂ := by
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable V hop
  haveI := ht.to_subtype
  have hh : (⋃ j : T, V j) = ⋃ j, V j := by simpa only [iUnion_subtype] using he
  have hu : μ₁.restrict (⋃ j : T, V j) = μ₂.restrict (⋃ j : T, V j) :=
    Measure.restrict_iUnion_congr.mpr fun j => hl j
  rwa [hh,Measure.restrict_eq_self_of_ae_mem h₁,Measure.restrict_eq_self_of_ae_mem h₂] at hu

theorem overlap (hX : Measurable X) (hw : Measurable w)
    (p : ι → Patch ν X w) (B : ι → Set U) (V : ι → Set S)
    (hop : ∀ j, IsOpen (V j)) (hb : ∀ j, MeasurableSet (B j))
    (h₁ : ∀ j, (p j).source = σ.restrict (B j))
    (h₂ : ∀ j, (p j).target = μ.restrict (V j))
    (h₃ : ∀ j, ∀ᵐ u ∂σ, w u ≠ 0 → (u ∈ B j ↔ X u ∈ V j))
    (hs : ∀ᵐ u ∂σ, w u ≠ 0 → X u ∈ ⋃ j, V j)
    (ht : ∀ᵐ z ∂μ, z ∈ ⋃ j, V j) :
    μ = Measure.map X (σ.withDensity w) := by
  refine glue_open V hop ?_ ht ?_
  · intro j
    have he : B j =ᵐ[σ.withDensity w] X ⁻¹' V j := by
      apply (ae_withDensity_iff hw).mpr
      filter_upwards [h₃ j] with u hu hn
      exact propext (hu hn)
    rw [← h₂,Patch.formula _ hX hw,h₁,Measure.restrict_map hX (hop j).measurableSet,
      ← Measure.restrict_congr_set he,restrict_withDensity (hb j)]
  · exact (ae_map_iff hX.aemeasurable (isOpen_iUnion hop).measurableSet).mpr
      ((ae_withDensity_iff hw).mpr hs)

/-- 对重叠图只需局部源、目标测度公式，无需假定有不相交的可测分割。 -/
structure Cover (ν : Measure E) (ι : Type*) (X : U → S)
    (w : U → ℝ≥0∞) (σ : Measure U) (μ : Measure S) where
  patches : ι → Patch ν X w
  B : ι → Set U
  V : ι → Set S
  op : ∀ j, IsOpen (V j)
  mb : ∀ j, MeasurableSet (B j)
  source : ∀ j, (patches j).source = σ.restrict (B j)
  target : ∀ j, (patches j).target = μ.restrict (V j)
  matching : ∀ j, ∀ᵐ u ∂σ, w u ≠ 0 → (u ∈ B j ↔ X u ∈ V j)
  mapped : ∀ j, MapsTo X (B j) (V j)
  active : ∀ᵐ u ∂σ, w u ≠ 0 → ∃ j, u ∈ B j

theorem Cover.formula (hX : Measurable X) (hw : Measurable w)
    (p : Cover ν ι X w σ μ)
    (hm : ∀ᵐ z ∂μ, z ∈ ⋃ j, p.V j)
    :
    μ = Measure.map X (σ.withDensity w) :=
  by
    refine overlap hX hw p.patches p.B p.V p.op p.mb p.source p.target p.matching ?_ hm
    filter_upwards [p.active] with u hu hn
    obtain ⟨j,hj⟩ := hu hn
    exact mem_iUnion.mpr ⟨j,p.mapped j hj⟩

end BoundaryArea.Atlas
