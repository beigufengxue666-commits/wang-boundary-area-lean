import BoundaryArea.SliceJacobian

/-! 四维归一化面积上界与等号刚性。从黎曼度量、曲率与边界假设出发。 -/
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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY22 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem boundary_measure_ne_top [MeasurableSpace M] [BorelSpace M] :
    μH[(3:ℝ)] ((I4).boundary M) ≠ ⊤ := by
  haveI : CompactSpace ((I4).boundary M) := by
    have h : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  have h : (surface ((I4).boundary M)) univ ≠ ⊤ := measure_ne_top _ _
  rw [surface,subspace_area] at h
  simpa using h

theorem sphere_measure_ne_top : μH[(3:ℝ)] (sphere (0:Space 4) 1) ≠ ⊤ := by
  haveI := dim_four
  haveI := sphere_finite (m:=3) (E:=Space 4)
  have h : (surface Dir) univ ≠ ⊤ := measure_ne_top _ _
  unfold surface Dir UnitDir at h
  rw [subspace_area] at h
  simpa using h

def referenceDir : Dir :=
  ⟨EuclideanSpace.single (0:Fin 4) (1:ℝ),by simp⟩

end BoundaryArea.Four
end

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY23 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M] [CompactSpace M]

variable [Nonempty ((I4).boundary M)]

/-- 四维归一化定理。边界上的形算子以外法向定义。 -/
theorem boundary_area4 [MeasurableSpace M] [BorelSpace M]
    (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1) :
    let A := (μH[(3:ℝ)] ((I4).boundary M)).toReal
    let S := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ S ∧ (A = S ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_slices4 hc referenceDir hr (fun q => ExitCoordinates.inner_slices hc referenceDir q hr)

/-- Borel 结构取自度量。不经 toReal 表述，并显式断言球面面积有限。 -/
theorem unit_area_rigidity4
    (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(3:ℝ)] ((I4).boundary M)
    let S := μH[(3:ℝ)] (sphere (0:Space 4) 1)
    A ≤ S ∧ S < ⊤ ∧ (A = S ↔ RoundAt ((I4).interior M) (0:Space 4) 1) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have ha := boundary_measure_ne_top (M:=M)
  have hs := sphere_measure_ne_top
  obtain ⟨h₁,h₂⟩ := boundary_area4 hr hc
  exact ⟨(ENNReal.toReal_le_toReal ha hs).mp h₁,lt_top_iff_ne_top.mpr hs,
    fun h => h₂.mp (congrArg ENNReal.toReal h),
    fun h => le_antisymm ((ENNReal.toReal_le_toReal ha hs).mp h₁)
      ((ENNReal.toReal_le_toReal hs ha).mp (h₂.mpr h).ge)⟩

end BoundaryArea.Four
end
