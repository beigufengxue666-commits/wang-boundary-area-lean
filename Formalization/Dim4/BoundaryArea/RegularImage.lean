import BoundaryArea.NaturalCoordinates

/-! 任意极点的正则出口像满测、真实出口换元，以及只需整弦与弱散度构造的四维条件定理。 -/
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

def exitMatrix (hc : (height4.boundaryForm M).lower 1) (c : Dir) :=
  (naturalCoordinates hc c).matrixAt hc c

def regularImage (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M) :=
  landing hc c (exitMatrix hc c) p '' regularDirs (exitMatrix hc c) p

/-- 原空间取标准 Borel 结构，结论直接作用在边界点集上。 -/
theorem regular_complement_null (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (p : (I4).boundary M) :
    letI := borel M
    letI : BorelSpace M := ⟨rfl⟩
    μH[(3:ℝ)] (((I4).boundary M) \ (Subtype.val '' regularImage hc c p)) = 0 := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have h : ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)), x ∈ regularImage hc c p :=
    (naturalCoordinates hc c).full hc c p
  have hn : μH[(3:ℝ)] ((regularImage hc c p)ᶜ) = 0 := by
    simpa only [ae_iff,Set.compl_setOf] using h
  have hh := (isometry_subtype_coe (s:=(I4).boundary M)).hausdorffMeasure_image
    (Or.inl (show (0:ℝ) ≤ 3 by norm_num)) ((regularImage hc c p)ᶜ)
  rw [hn] at hh
  refine measure_mono_null ?_ hh
  intro x hx
  exact ⟨⟨x,hx.1⟩,fun h => hx.2 ⟨_,h,rfl⟩,rfl⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem regular_full4 (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (p : (I4).boundary M) :
    ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)), x ∈ regularImage hc c p :=
  (naturalCoordinates hc c).full hc c p

theorem exit_formula4 (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (p : (I4).boundary M) :
    surface ((I4).boundary M) =
      Measure.map (landing hc c (exitMatrix hc c) p)
        ((Angle.directions 3 c).withDensity (jacWeight (exitMatrix hc c p))) :=
  (naturalCoordinates hc c).pushforward hc c p

local instance naturalAreaTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem area_from_frames4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower 1)
    (d : ∀ p, (naturalCoordinates hc c).Frames hc c p)
    (a : ∀ p, (d p).Prepared) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_coverage4 hr hc (naturalCoordinates hc c) d a

end BoundaryArea.Four
end
