import BoundaryArea.DiskPolar
import BoundaryArea.DiskCover
import BoundaryArea.PoleAxis
import BoundaryArea.WallBent

/-! 在每个边界点构造一个共同的短极坐标图。全部最短向量一一覆盖闭球。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance ballTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


def IsPoleBall {p : (I4).boundary M} (c : Dir) (f : Polar (Space 4) p) (r : ℝ) : Prop :=
  0 < r ∧ f.toFlow.D = f.T ∧ BijOn f.F f.T (closedBall (p:M) r) ∧
    (∀ z ∈ f.T, z ≠ 0 → 0 < inner ℝ z (c:Space 4)) ∧
    (∀ u v, f.G 0 u v = inner ℝ u v)

theorem ball_of_radius {p : (I4).boundary M} {G : Space 4 → Form (Space 4)}
    {L : Space 4 ≃L[ℝ] Space 4} {r : ℝ} {c : Dir}
    {d : NormalDisk G (extChartAt I4 (p:M) (p:M))}
    (he : EqOn G (metricIn I4 (p:M)) (range I4))
    (hL : ∀ a b, G (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (ha : ∀ z, inner ℝ z (c:Space 4) = ‖height4.raw (p:M)‖⁻¹ * height4.h (L z))
    (a : d.Radius L height4.h r)
    (hs : ((extChartAt I4 (p:M)).symm ∘ d.map L) '' d.domain L r = closedBall (p:M) r) :
    IsPoleBall c (a.polar he height4.model hL) r := by
  have hi := a.injective he height4.model hL
  rw [a.shortest] at hi
  refine ⟨a.pos,a.shortest he height4.model hL,
    ⟨mapsTo_iff_image_subset.mpr hs.le,hi,hs.ge⟩,?_,?_⟩
  · intro z hz hn
    rw [ha]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (height4.raw_ne _))) (a.inward z hz hn)
  · intro u v
    change G (d.map L 0) (fderiv ℝ (d.map L) 0 u) (fderiv ℝ (d.map L) 0 v) = _
    rw [d.zero,(d.strict L).hasFDerivAt.fderiv]
    exact hL u v

theorem local_polar4 (hc : (height4.boundaryForm M).lower 1) (p : (I4).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 4) p) (r : ℝ), IsPoleBall c f r := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  obtain ⟨d⟩ := normal_disk hg (by simpa using hd)
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨r,a⟩ := d.radius L he height4.model (height4.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨s,b,hs⟩ := a.covers
  exact ⟨_,s,ball_of_radius he hL ha b hs⟩

end BoundaryArea.Four
