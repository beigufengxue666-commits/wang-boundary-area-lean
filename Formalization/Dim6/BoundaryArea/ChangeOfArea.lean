import BoundaryArea.LocalInverse
import BoundaryArea.MetricChange

/-! 从局部微分到内蕴面积的精确公式。正则集外的端点取固定值以获得可测延拓。 -/
noncomputable section
open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Y} {w : X → ℝ} {R : Set X}

structure RegularMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Y) (w : X → ℝ) (R : Set X) : Prop where
  op : IsOpen R
  zero : ∀ x ∉ R, w x = 0
  pos : ∀ x ∈ R, 0 < w x
  defaultValue : ∃ y, ∀ x ∉ R, F x = y
  cw : ContinuousOn w R
  cf : ContinuousOn F R
  inj : InjOn F R
  charts : ∀ x ∈ R, Nonempty (Charts E F x (w x))

theorem RegularMap.differential [CompleteSpace E] (d : RegularMap E F w R) :
    Differential E F w R where
  op := d.op
  zero := d.zero
  pos := d.pos
  cw := fun _ hx => d.cw.continuousAt (d.op.mem_nhds hx)
  cf := fun _ hx => d.cf.continuousAt (d.op.mem_nhds hx)
  inj := d.inj
  maps := by
    intro x hx U hu
    obtain ⟨h⟩ := d.charts x hx
    exact h.open_at (d.cf.continuousAt (d.op.mem_nhds hx)) hu
  deriv := by
    intro x hx
    obtain ⟨h⟩ := d.charts x hx
    obtain ⟨G,he,hg⟩ := h.normalized
    exact ⟨h.P,h.Q,h.L,G,h.hp,h.hq,he,hg,h.jac⟩

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem measurable_default (ho : IsOpen R) (hf : ContinuousOn F R) {y : Y}
    (h : ∀ x ∉ R, F x = y) : Measurable F := by
  apply measurable_of_restrict_of_restrict_compl ho.measurableSet
  · exact hf.restrict.measurable
  · have he : Rᶜ.restrict F = fun _ => y := funext fun x => h x x.property
    rw [he]
    exact measurable_const

theorem RegularMap.mx (d : RegularMap E F w R) : Measurable F := by
  obtain ⟨y,hy⟩ := d.defaultValue
  exact measurable_default d.op d.cf hy

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem RegularMap.mw (d : RegularMap E F w R) : Measurable w :=
  measurable_default d.op d.cw d.zero

theorem RegularMap.formula [SecondCountableTopology Y] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (d : RegularMap E F w R)
    (he : finrank ℝ E = m) {A : Set X} (ha : MeasurableSet A) (hs : R ⊆ A)
    (hg : ∀ᵐ y ∂μH[(m:ℝ)], y ∈ F '' R) :
    μH[(m:ℝ)] = Measure.map F (((μH[(m:ℝ)]).restrict A).withDensity
      (fun x => ENNReal.ofReal (w x))) := by
  haveI := FiniteDimensional.complete ℝ E
  exact d.differential.restricted he d.mx d.mw ha hs hg

end BoundaryArea.MetricVolume
