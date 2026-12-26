import BoundaryArea.BoundaryCover

/-! 单独的面积上界不使用边界外的短程比较或另行提供的正交坐标图。 -/
noncomputable section
set_option maxHeartbeats 1600000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 1 M] [RiemannianBundle (fun x : M => TangentSpace I4 x)]
    [IsRiemannianManifold I4 M]
    [IsContMDiffRiemannianBundle I4 2 (Space 4) (fun x : M => TangentSpace I4 x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty ((I4).boundary M)]
    {P : Type*} [TopologicalSpace P] [T2Space P] {c : Dir}
    {b : (I4).boundary M × (I4).boundary M → ℝ}

theorem covered_upper4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (s : ∀ p, MetricPaths P c (finiteCharts M) (height4.boundaryForm M).matrix b p)
    (a : ∀ p, LocalConstruction (s p).paths) :
    μH[(3:ℝ)] ((I4).boundary M) ≤ μH[(3:ℝ)] (sphere (0:Space 4) 1) := by
  by_cases hm : surface ((I4).boundary M) = 0
  · have he := boundary_area (Y:=M) I4 3
    rw [ModelWithCorners.compl_interior] at he
    norm_num at he
    have hz : μH[(3:ℝ)] ((I4).boundary M) = 0 := by
      rw [← he]
      simpa [surface] using congrArg (fun μ : Measure ((I4).boundary M) => μ univ) hm
    exact hz.trans_le (zero_le _)
  haveI : NeZero (surface ((I4).boundary M)) := ⟨hm⟩
  let z := Classical.choice (inferInstance : Nonempty ((I4).boundary M))
  let f := (s z).paths.scan hr
  have hg : ∀ᵐ p ∂surface ((I4).boundary M), HasChart p := by
    filter_upwards [f.slices.full (by norm_num)] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact f.at_endpoint u hu
  obtain ⟨p,hp⟩ := hg.exists
  exact upper4 (height4.boundaryForm M) hr hc hp (s p).paths (a p)

end BoundaryArea.Four
