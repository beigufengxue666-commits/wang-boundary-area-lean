import BoundaryArea.ExtendVector
import BoundaryArea.Torsion

/-! Levi-Civita 联络的逐点唯一性。比较对象只需在 C¹ 场上满足无挠与相容。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open VectorField Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {x : M} {X Y : ∀ y : M, TangentSpace I y}

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y)]

theorem covariant_unique
    (A : (∀ y : M, TangentSpace I y) → TangentSpace I x → TangentSpace I x)
    (ht : ∀ U W, SmoothFieldAt I U x → SmoothFieldAt I W x →
      A W (U x) - A U (W x) = mlieBracket I U W x)
    (hm : ∀ U W, SmoothFieldAt I U x → SmoothFieldAt I W x → ∀ v : TangentSpace I x,
      (show ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun y => inner ℝ (U y) (W y)) x v) =
        inner ℝ (A U v) (W x) + inner ℝ (U x) (A W v))
    (hx : SmoothFieldAt I X x) (v : TangentSpace I x) :
    A X v = covariant I X x v := by
  let D := fun U W : ∀ y : M, TangentSpace I y => A W (U x) - covariant I W x (U x)
  let P := fun U : ∀ y : M, TangentSpace I y => SmoothFieldAt I U x
  have hs : ∀ U W, P U → P W → D U W = D W U := by
    intro U W hu hw
    have he := (ht U W hu hw).trans (covariant_torsion U W x).symm
    dsimp only [D]
    rw [sub_eq_iff_eq_add.mp he]
    abel
  have hk : ∀ U W Z, P U → P W → P Z →
      inner ℝ (D U W) (Z x) + inner ℝ (W x) (D U Z) = 0 := by
    intro U W Z _ hw hz
    have he := (hm W Z hw hz (U x)).symm.trans (covariant_metric hw hz (U x))
    dsimp only [D]
    rw [inner_sub_left,inner_sub_right]
    linarith
  obtain ⟨U,hu,he⟩ := extend_vector v
  have h := symmetric_skew_zero (P:=P) (D:=D) (F:=fun W => W x) hs hk
    (fun w => extend_vector w) U X hu hx
  dsimp only [D] at h
  rwa [he,sub_eq_zero] at h

end BoundaryArea.LC
