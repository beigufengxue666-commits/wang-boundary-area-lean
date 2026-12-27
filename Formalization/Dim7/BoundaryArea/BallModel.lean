import BoundaryArea.Domain
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # 带边界的等距与 Hausdorff 面积 -/
noncomputable section
open MeasureTheory Set Filter Metric Topology
namespace BoundaryArea.Rigidity
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace Y]
    {O : Set Y} {F : E → Y} {c : E} {p : Y}

/-- 等距并保留内部，因而也保留边界。球心位于 c。 -/
def Round (O : Set Y) (c : E) : Prop :=
  ∃ e : Y ≃ᵢ closedBall c 1, ∀ y, y ∈ O ↔ (e y : E) ∈ ball c 1

theorem round_of_polar [ProperSpace E] (h : PolarImage (ball c 1) F p)
    (hs : Segments (F '' ball c 1)) (hc : ContinuousOn F (closedBall c 1))
    (hd : Dense (F '' ball c 1)) (ho : F '' ball c 1 = O) : Round O c := by
  let f : closedBall c 1 → Y := fun x => F x
  have hi : Isometry f := Isometry.of_dist_eq (fun x y =>
    completion_dist h hs hc x.property y.property)
  have hclosed := ((isCompact_closedBall c 1).image_of_continuousOn hc).isClosed
  have hsub := closure_minimal (image_mono (f := F) (show ball c 1 ⊆ closedBall c 1 from ball_subset_closedBall)) hclosed
  rw [hd.closure_eq] at hsub
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hf⟩ := hsub (mem_univ y)
    exact ⟨⟨x,hx⟩,hf⟩
  let e : (closedBall c 1) ≃ Y := Equiv.ofBijective f ⟨hi.injective, hsur⟩
  let j := IsometryEquiv.mk e hi
  refine ⟨j.symm, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := j.surjective y
  rw [j.symm_apply_apply,← ho]
  change F z ∈ F '' ball c 1 ↔ (z:E) ∈ ball c 1
  constructor
  · rintro ⟨x,hx,he⟩
    have he' : (⟨x,ball_subset_closedBall hx⟩ : closedBall c 1) = z := hi.injective he
    rw [← he']
    exact hx
  · exact fun hz => mem_image_of_mem _ hz

omit [InnerProductSpace ℝ E] in
theorem Round.hausdorff [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y]
    (h : Round O c) (m : ℕ) : μH[(m:ℝ)] (Oᶜ) = μH[(m:ℝ)] (sphere c 1) := by
  obtain ⟨e,he⟩ := h
  let j : Y → E := fun y => (e y : E)
  have hi : Isometry j := Isometry.of_dist_eq (fun x y => e.isometry.dist_eq x y)
  have hh : j '' Oᶜ = sphere c 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hn : (e y : E) ∉ ball c 1 := fun hh => hy ((he y).mpr hh)
      exact le_antisymm (e y).property (not_lt.mp hn)
    · intro hx
      have h₁ : dist x c = 1 := hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,h₁.le⟩
      refine ⟨y,?_,congrArg Subtype.val hy⟩
      intro hO
      have hm := (he y).mp hO
      rw [hy] at hm
      exact h₁.not_lt hm
  rw [← hh]
  exact (hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) _).symm

end BoundaryArea.Rigidity
