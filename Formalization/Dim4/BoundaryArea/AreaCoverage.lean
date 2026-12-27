import BoundaryArea.ExitMeasure

/-! 在实际正则出口像上取得散度极限，直接推出四维面积上界和等号刚性。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]

namespace ExitCoordinates

local instance coveredRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {e : ExitCoordinates M} {hc : (height4.boundaryForm M).lower 1}
local notation "D₀" => e.matrixAt hc c
namespace Frames
variable (d : Frames e hc c p)

variable [MeasurableSpace M] [BorelSpace M]
open Weak
structure Approximation (L δ : ℝ) where
  J : ℕ → (I4).boundary M → Jet
  W : (I4).boundary M → Coeff 3
  K : ℝ
  hK : 0 ≤ K
  hW : ∀ x, W x ⬝ᵥ W x ≤ 1
  estimates : ∀ᶠ j in atTop,
    (∀ x, δ/2 ≤ dist x p → dist x p ≤ L * (J j x).b ∧ Upper (J j x).H K) ∧
    Continuous (flux p δ W (J j)) ∧
    LocalDivergence (fun x => truncated p δ (J j) x + flux p δ W (J j) x)
  computation : ∀ u, ∀ hu : (D₀ p u).det ≠ 0, δ/2 ≤ dist (landing hc c D₀ p u) p →
    Nonempty (Assembly (fun j => J j (landing hc c D₀ p u)) (d.ray u hu).data.intrinsic)

variable {d} {L δ : ℝ}

theorem Approximation.family (q : Approximation d L δ) :
    Nonempty (Family p L δ d.divergence) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 q.estimates
  have he := fun j => hN (j+N) (Nat.le_add_left _ _)
  refine ⟨⟨fun j => q.J (j+N),q.W,q.K,q.hK,q.hW,
    fun j x hx => ((he j).1 x hx).1,fun j x hx => ((he j).1 x hx).2,
    fun j => (he j).2.1,fun j => (he j).2.2,?_⟩⟩
  filter_upwards [e.full hc c p] with x hx hr
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨T⟩ := q.computation u hu hr
  let z := d.ray u hu
  have h := T.limit z.positive
  rw [z.data.intrinsic_div z.positive] at h
  exact h.comp (tendsto_add_atTop_nat N)

def Prepared (d : Frames e hc c p) : Prop :=
  ∃ L > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), Nonempty (Approximation d L δ)

theorem Prepared.approx (h : d.Prepared) (hp : HasChart p) :
    LocalApprox p d.divergence := by
  obtain ⟨L,hL,hf⟩ := h
  refine ⟨hp,L,hL,?_⟩
  filter_upwards [hf] with δ hδ
  obtain ⟨q⟩ := hδ
  exact q.family

end Frames
end ExitCoordinates

variable [MeasurableSpace M] [BorelSpace M]

local instance coveredAreaTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem area_from_coverage4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower 1) (e : ExitCoordinates M)
    (d : ∀ p, e.Frames hc c p)
    (a : ∀ p, (d p).Prepared) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  covered_scan_area4 (finiteCharts M) (wall_short hc) ((height4.boundaryForm M).convex hc)
    (fun p => (d p).toScan hr) (fun p hp => (a p).approx hp)

end BoundaryArea.Four
end
