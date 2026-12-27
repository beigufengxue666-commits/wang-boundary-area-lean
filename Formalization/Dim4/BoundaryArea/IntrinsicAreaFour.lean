import BoundaryArea.RiemannianAreaFour

/-! 四维从光滑黎曼张量直接构造距离并推出面积比较及等号刚性。 -/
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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
/-- 在连通扩展度量空间上，每两个点的扩展距离都有限。 -/
theorem connected_distance_finite {X : Type*} [EMetricSpace X] [ConnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  let S := EMetric.ball y ⊤
  have h : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,EMetric.isOpen_ball⟩
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    refine mem_of_superset (EMetric.ball_mem_nhds a (by simp : (0:ℝ≥0∞) < ⊤)) ?_
    intro b hb h'
    have hab : edist a b < ⊤ := by rw [edist_comm]; exact EMetric.mem_ball.mp hb
    exact ha (EMetric.mem_ball.mpr ((edist_triangle a b y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hab,EMetric.mem_ball.mp h'⟩)))
  have hu : S = univ := h.eq_univ ⟨y,by simp [S]⟩
  have hx : x ∈ S := by rw [hu]; exact mem_univ x
  exact (EMetric.mem_ball.mp hx).ne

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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
/-- 在原来的流形拓扑上构造黎曼距离。 -/
def intrinsicMetric (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)] :
    MetricSpace M := by
  letI : IsContinuousRiemannianBundle (Space 4) (fun y : M => TangentSpace I4 y) := by
    obtain ⟨g,hg,he⟩ := H.exists_contMDiff
    exact ⟨g,hg.continuous,he⟩
  letI := EmetricSpace.ofRiemannianMetric I4 M
  exact EMetricSpace.toMetricSpace (fun x y : M => connected_distance_finite x y)

theorem intrinsicMetric_riemannian :
    letI := intrinsicMetric M
    IsRiemannianManifold I4 M := by
  letI := intrinsicMetric M
  exact ⟨fun _ _ => rfl⟩

theorem intrinsicMetric_distance (x y : M) :
    (letI := intrinsicMetric M; edist x y) = riemannianEDist I4 x y := rfl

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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
local instance intrinsicSmoothTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance intrinsicSmoothThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)


variable [Nonempty ((I4).boundary M)] {k : ℝ}
/-- 仅给黎曼张量的光滑四维定理。度量空间和测度空间在结论内部构造。 -/
theorem intrinsic_boundary_area4 (hk : 0 < k) :
    letI := intrinsicMetric M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    RicciSign I4 M → (height4.boundaryForm M).lower k →
      k^3 * A ≤ S ∧ (k^3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) := by
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I4 M := hi
  exact fun hr hc => smooth_boundary_area4 hk hr hc

end BoundaryArea.Four
end
