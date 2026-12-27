import Eight.DistanceTest
import Eight.Limit

/-! 将谱修正化为边界上的 Poincaré 不等式。 -/
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance lipTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)



theorem profile_lipschitz {Y : Type*} [MetricSpace Y] [CompactSpace Y] (p : Y) :
    LipschitzWith (⟨diam (univ : Set Y),diam_nonneg⟩ : ℝ≥0) (profile p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h (z : Y) := dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ p) (mem_univ z)
  rw [Real.dist_eq]
  have he : profile p x - profile p y = ((dist p x + dist p y)/2) * (dist p y - dist p x) := by
    unfold profile
    ring
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (dist p x + dist p y)/2 by positivity)]
  apply mul_le_mul _ _ (abs_nonneg _) diam_nonneg
  · change _ ≤ diam (univ : Set Y)
    linarith only [h x,h y]
  rw [abs_sub_comm,dist_comm p x,dist_comm p y]
  exact abs_dist_sub_le x y p

variable [MeasurableSpace M] [BorelSpace M]


def LipschitzTest (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [MeasurableSpace M] [BorelSpace M] : Prop :=
  ∀ (f : M → ℝ) (e : (I8).boundary M → ℝ), (∃ K, LipschitzWith K f) →
    (∀ᵐ x ∂(surface ((I8).boundary M)), wallEnergy f x (e x)) →
    Collar.Tested (surface ((I8).boundary M)) (fun x => f (x:M)) e

theorem credit_of_lipschitz (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (ht : LipschitzTest M) (p : (I8).boundary M) :
    Collar.Spectral (surface ((I8).boundary M)) (fun x => half (p,x)) (fun x => cosine hc c (exitMatrix hc c) (p,x)) := by
  let e := fun x => 4*half (p,x)^2 * (1-cosine hc c (exitMatrix hc c) (p,x)^2)
  have he : ∀ᵐ x ∂(surface ((I8).boundary M)), wallEnergy (profile (p:M)) x (e x) := by
    have hx : ∀ᵐ x ∂(surface ((I8).boundary M)), x ∈ regularImage hc c p := (naturalCoordinates hc c).full hc c p
    exact hx.mono fun _ h => profile_energy hc c p h
  exact (ht _ e ⟨_,profile_lipschitz _⟩ he).spec (Eventually.of_forall (profile_half p))
    (Eventually.of_forall fun _ => rfl)

end BoundaryArea.Eight
end
