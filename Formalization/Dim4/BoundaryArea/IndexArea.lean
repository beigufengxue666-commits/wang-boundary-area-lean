import BoundaryArea.EndpointComparison

/-! 四维归一化面积上界和等号刚性的条件定理。全弦的平行移动与指标型从度量构造。 -/
noncomputable section
set_option maxHeartbeats 550000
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

variable [CompactSpace M]
local instance linkRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

variable (W : ∀ u, ∀ h : u ∈ regularDirs (exitMatrix hc c) p, EndpointLink hc c p u h)

def exitDivergence : (I4).boundary M → ℝ :=
  ExitCoordinates.Frames.transport (regularDirs D₀ p) (X₀) (fun u h => (W u h).value)

theorem divergence_at {u : Dir} (h : u ∈ regularDirs D₀ p) :
    exitDivergence hc c p W (X₀ u) = (W u h).value :=
  ExitCoordinates.Frames.transport_eq ((naturalCoordinates hc c).injective hc c p)
    (fun v hv => (W v hv).value) u h

variable [MeasurableSpace M] [BorelSpace M]

def comparisonCover (hr : RicciSign I4 M) (f : FlatPull hc c p) : IndexCover c b₀ p where
  flow := A₀
  X := X₀
  D := D₀ p
  d := exitDivergence hc c p W
  localMap := (naturalCoordinates hc c).actual_map hc c p
  inward := (naturalCoordinates hc c).actual_inward hc c p
  full := (naturalCoordinates hc c).full hc c p
  reverse := fun _ h => reverse_cosine hc c D₀ ((naturalCoordinates hc c).injective hc c p) h
  estimate := by
    intro u h
    rw [divergence_at hc c p W h]
    exact ((W u h).compare hr).1
  rigid := fun u h ha he => FlatPull.good hc c p f u h ha (((W u h).compare hr).2 he)

theorem area_from_index4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (w : ∀ q u, ∀ h : u ∈ regularDirs D₀ q, EndpointLink hc c q u h)
    (f : ∀ q, FlatPull hc c q)
    (a : ∀ q, HasChart q → Weak.LocalApprox q (exitDivergence hc c q (w q))) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  index_cover_area4 (finiteCharts M) (wall_short hc)
    (fun q => comparisonCover hc c q (w q) hr (f q)) a

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 510000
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

variable [CompactSpace M]
local instance upperRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

variable [MeasurableSpace M] [BorelSpace M]

/-- 面积不等式只需一个极点，完全不使用等号处的拉回假设。 -/
theorem area_bound_from_index4 (hr : RicciSign I4 M)
    (W : ∀ u, ∀ h : u ∈ regularDirs D₀ p, EndpointLink hc c p u h)
    (a : Weak.LocalApprox p (exitDivergence hc c p W)) :
    (μH[(3:ℝ)] ((I4).boundary M)).toReal ≤
      (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : Nonempty Dir := ⟨c⟩
  haveI : CompactSpace ((I4).boundary M) := by
    have h : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  let e := naturalCoordinates hc c
  have map := e.actual_map hc c p
  obtain ⟨q,hq,eq⟩ := map.inverse_weight
  have hf := e.pushforward hc c p
  obtain ⟨hi,hu,_⟩ := MetricVolume.reciprocal map.mx map.mw map.zero map.pos hf hq eq
  have hm : ∀ᵐ x ∂surface ((I4).boundary M), 1 + exitDivergence hc c p W x + 0 ≤ q x := by
    filter_upwards [e.full hc c p] with x hx
    obtain ⟨u,h,rfl⟩ := hx
    rw [add_zero,eq u h]
    change 1 + exitDivergence hc c p W (X₀ u) ≤ 2 / |(D₀ p u).det|
    rw [divergence_at hc c p W (u:=u) h]
    exact ((W u h).compare hr).1.1
  obtain ⟨_,_,_,area,_⟩ := balance (c:=fun _ => 0) (Classical.choice a.smoothing) hi
    measurable_const.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl) hm hu
  have ha := total_area I4 M
  rw [ModelWithCorners.compl_interior] at ha
  have hs : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  exact ha.symm.trans_le (area.trans_eq hs)

end BoundaryArea.Four
end
