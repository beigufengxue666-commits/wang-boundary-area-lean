import BoundaryArea.CoveredScan

/-! 正则方向上的实际换元公式。沿弦数据只用于后面的逐点比较，满测性来自几何。 -/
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

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

local notation "D₀" => e.matrixAt hc c

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_hit {θ : Dir} (hu : θ ∈ regularDirs D₀ p) :
    Hits (polarAt hc c p).toFlow θ (landing hc c D₀ p θ) := by
  rw [e.agrees hc c p hu]
  rw [e.directions hc c p] at hu
  exact (interior_subset hu).1

theorem actual_map : MetricVolume.RegularMap (Space 3) (landing hc c D₀ p)
    (fun u => |(D₀ p u).det|) (regularDirs D₀ p) := by
  have ho : IsOpen (regularDirs D₀ p) := by
    rw [e.directions hc c p]
    exact isOpen_interior
  have ht : ContinuousOn (landing hc c D₀ p) (regularDirs D₀ p) :=
    (polarAt_full hc c p).hit_continuous hc (fun _ hu => e.actual_hit hc c p hu)
  have hp : ∀ u ∈ regularDirs D₀ p, 0 < |(D₀ p u).det| := fun _ hu => abs_pos.mpr hu
  have hq := fun u (hu : u ∈ regularDirs D₀ p) => e.exit_chart hc c p hu
  exact ⟨ho,fun _ hu => abs_eq_zero.mpr (not_ne_iff.mp hu),hp,⟨p,fun _ hu => if_neg hu⟩,
    MetricVolume.weight_of_charts ho ht hp hq,ht,e.injective hc c p,hq⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_inward : regularDirs D₀ p ⊆ facing c := by
  intro u hu
  apply (polarAt_full hc c p).facing (D:=D₀ p)
  exact (show p ≠ landing hc c D₀ p u from
    dist_pos.mp (show 0 < dist p (landing hc c D₀ p u) from (e.actual_hit hc c p hu).1)).symm

theorem pushforward :
    surface ((I4).boundary M) =
      Measure.map (landing hc c D₀ p) ((Angle.directions 3 c).withDensity (jacWeight (D₀ p))) :=
  (e.actual_map hc c p).formula (m:=3) (by simp [Space]) (facing_open c).measurableSet
    (e.actual_inward hc c p) (e.full hc c p)

end ExitCoordinates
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

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]

namespace ExitCoordinates

local instance coveredTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {e : ExitCoordinates M} {hc : (height4.boundaryForm M).lower 1}
local notation "D₀" => e.matrixAt hc c
structure Frames (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (p : (I4).boundary M) where
  along : ∀ θ ∈ regularDirs (e.matrixAt hc c) p,
    FramedChord (polarAt hc c p) (landing hc c (e.matrixAt hc c) p θ) θ
      (e.matrixAt hc c p θ)
      (cosine hc c (e.matrixAt hc c) (p,landing hc c (e.matrixAt hc c) p θ))

namespace Frames
variable (d : Frames e hc c p)

def chord (θ : Dir) (hu : θ ∈ regularDirs D₀ p) :=
  (d.along θ hu).assemble ((height4.boundaryForm M).matrix (landing hc c D₀ p θ)) hu

open Classical in
def transport {X Y : Type*} (S : Set X) (f : X → Y) (g : ∀ u ∈ S, ℝ) (y : Y) :=
  if h : y ∈ f '' S then g h.choose h.choose_spec.1 else 0

theorem transport_eq {X Y : Type*} {S : Set X} {f : X → Y} (hf : InjOn f S)
    (g : ∀ u ∈ S, ℝ) (x : X) (hx : x ∈ S) : transport S f g (f x) = g x hx := by
  have he : f x ∈ f '' S := ⟨x,hx,rfl⟩
  rw [transport,dif_pos he]
  exact congrArg (fun y : S => g y.1 y.2)
    (show (⟨he.choose,he.choose_spec.1⟩ : S) = ⟨x,hx⟩ from
      Subtype.ext (hf he.choose_spec.1 hx he.choose_spec.2))

def divergence : (I4).boundary M → ℝ :=
  transport (regularDirs D₀ p) (landing hc c D₀ p) (fun θ hu => (d.chord θ hu).d)

open Classical in
def jacobian (θ : Dir) : ℝ :=
  if h : θ ∈ regularDirs D₀ p then
    ((d.chord θ h).cols.J (2*half (p,landing hc c D₀ p θ))).det else 0

theorem divergence_eq (θ : Dir) (hu : θ ∈ regularDirs D₀ p) :
    d.divergence (landing hc c D₀ p θ) = (d.chord θ hu).d :=
  transport_eq (e.injective hc c p) (fun u h => (d.chord u h).d) θ hu

def ray (θ : Dir) (hu : θ ∈ regularDirs D₀ p) :
    MetricRay (polarAt hc c p) (landing hc c D₀ p θ) θ
      ((height4.boundaryForm M).matrix (landing hc c D₀ p θ)) (D₀ p θ)
      (cosine hc c D₀ (p,landing hc c D₀ p θ))
      (d.divergence (landing hc c D₀ p θ)) (d.jacobian θ) := by
  rw [d.divergence_eq θ hu,jacobian,dif_pos hu]
  exact (d.chord θ hu).complete (polarAt_full hc c p) (wall_short hc)
    (e.actual_hit hc c p hu) hu (cosine_pos hc c D₀ (d.chord θ hu).distinct)

variable [MeasurableSpace M] [BorelSpace M]

def toScan (hr : RicciSign I4 M) :
    CoveredScan c (height4.boundaryForm M).matrix (cosine hc c D₀) p where
  flow := polarAt hc c p
  X := landing hc c D₀ p
  D := D₀ p
  d := d.divergence
  localMap := e.actual_map hc c p
  inward := e.actual_inward hc c p
  full := e.full hc c p
  shot := fun θ hu => ⟨reverse_cosine hc c D₀ (e.injective hc c p) hu,
    d.jacobian θ,⟨(d.ray θ hu).toRay.toShot hr⟩⟩

end Frames
end ExitCoordinates
end BoundaryArea.Four
end
