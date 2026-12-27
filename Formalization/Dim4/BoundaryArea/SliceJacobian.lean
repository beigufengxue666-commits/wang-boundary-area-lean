import BoundaryArea.SliceColumns

/-! 真实等深面投影的行列式下界、积分比较及截面构造。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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
local instance comparisonTwoY19 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 4)

variable {q : (I4).boundary M} {b : WallTube q} {A : ℝ}

local notation "φ₀" => extChartAt I4 (q:M)
local notation "L₀" => liftAt I4 (q:M) (d.point u)
local notation "D₁" => d.surfaceDiff u (q:M)
local notation "v₀" => b.d.normalField (extChartAt I4 (q:M) (d.point u))
variable (hcont : ∀ y : M, footM y ∈ (I4).boundary M → depthM y = r → ContinuousAt footM y)

include hcont in
theorem lower_det (hu : u ∈ R₀) (hp : b.Patch A k y₀) (hr : RicciSign I4 M) :
    let e := radialSolution hc c p u hu.1
    (1+k*r)^3 * ((e.v.J s₀).det/d.rate u) ≤ d.weight u := by
  intro e
  haveI : FiniteDimensional ℝ (TangentSpace I4 y₀) :=
    FiniteDimensional.of_injective (coframe I4 y₀).toLinearEquiv.toLinearMap (coframe I4 y₀).injective
  have hd : Module.finrank ℝ (TangentSpace I4 y₀) = 4 :=
    (coframe I4 y₀).toLinearEquiv.finrank_eq.trans (by simp)
  obtain ⟨U,L,hs,hL,hi,_⟩ := polarAt_origin hc c p
  let Z := (L₀).comp D₁
  let N := -L₀ v₀
  let W := rotation hc c p u hu.1 L
  have hw : Wᵀ * W = 1 := rotation_orth hc c p u hu.1 hs hL hi
  obtain ⟨hn,ha,hz⟩ := d.angle_projection u hu hp
  have ht : 0 < d.rate u := (d.step_spec u hu).pos
  have hJ : 0 ≤ (e.v.J s₀).det := (d.density u hr hu).1.le
  have hfac : 0 ≤ 1+k*r := add_nonneg zero_le_one (mul_nonneg d.curvature.1.le d.positive.le)
  have hE : ∀ v, (1+k*r)^2 * ‖Z v‖^2 ≤ ‖d.wallDiff u v‖^2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq,show Z v = L₀ (D₁ v) from rfl,d.lift_pair u hp]
    exact (d.projection_diff u hcont hu hp).2 v
  have hj : ∀ i j : Fin 3, inner ℝ (Z (axis j)) (e.vec i.succ s₀) = (e.v.J s₀ * W) i j :=
    d.component u hu hp hs hL hi
  exact slice_projection (E:=TangentSpace I4 y₀) (B:=fun i => e.vec i s₀) (N:=N) hd
    (e.ortho _ (Ioo_subset_Icc_self (d.radius_mem u hu))) hn Z hz ha hw ht hj hJ hfac hE

end Level

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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
local instance comparisonTwoY20 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

def jac (v : Dir) := (R₀).indicator d.weight v

theorem jac_on (hu : u ∈ R₀) : d.jac u = d.weight u :=
  Set.indicator_of_mem hu _

theorem jac_nonneg (v : Dir) : 0 ≤ d.jac v := by
  by_cases h : v ∈ R₀
  · rw [d.jac_on v h];exact abs_nonneg _
  · rw [jac,Set.indicator_of_notMem h]

variable [MeasurableSpace M] [BorelSpace M]

theorem change (hcont : ∀ y : M, footM y ∈ (I4).boundary M → depthM y = r → ContinuousAt footM y)
    (hh : ∀ v ∈ R₀, ContDiffAt ℝ 1 (d.coordinateMap v) ((E₀).src v v) ∧ 0 < d.weight v) :
    MetricVolume.RegularMap (Space 3) d.project d.jac R₀ := by
  have ho := selected_open hc c p K r
  have hf : ContinuousOn d.project R₀ :=
    fun v hv => (d.project_cont v hcont hv).continuousWithinAt
  have hp : ∀ v ∈ R₀, 0 < d.jac v := fun v hv => (hh v hv).2.trans_eq (d.jac_on v hv).symm
  have hs : ∀ v ∈ R₀, Nonempty (MetricVolume.Charts (Space 3) d.project v (d.jac v)) := by
    intro v hv
    rw [d.jac_on v hv]
    exact d.chart_input v (hh v hv).1 (hh v hv).2
  refine ⟨ho,fun _ hv => Set.indicator_of_notMem hv _,hp,⟨p,?_⟩,
    MetricVolume.weight_of_charts ho hf hp hs,hf,d.project_inj,hs⟩
  intro v hv
  rw [project,dif_neg hv]

end Level

variable [MeasurableSpace M] [BorelSpace M]

theorem original_mass :
    (∫ u, |(D₀ p u).det| ∂Angle.directions 3 c) = (surface ((I4).boundary M)).real univ := by
  haveI : CompactSpace ((I4).boundary M) := by
    have h : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  haveI := dim_four
  haveI : Nonempty Dir := ⟨c⟩
  have H := (E₀).actual_map hc c p
  have hf : surface ((I4).boundary M) =
      Measure.map X₀ ((Angle.directions 3 c).withDensity (jacWeight (D₀ p))) :=
    H.formula (m:=3) (by simp [Space]) (facing_open c).measurableSet
      ((E₀).actual_inward hc c p) ((E₀).full hc c p)
  exact (Collar.total_mass H.mx H.mw (fun _ => abs_nonneg _) hf).2

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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
local instance comparisonTwoY21 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 4)
variable (hcont : ∀ y : M, footM y ∈ (I4).boundary M → depthM y = r → ContinuousAt footM y)

include hcont in
theorem weight_estimate (hr : RicciSign I4 M) (hu : u ∈ R₀) :
    ContDiffAt ℝ 1 (d.coordinateMap u) a₀ ∧ 0 < d.weight u ∧
    Hit |(D₀ p u).det| ℓ₀ β₀ r k K (d.weight u) (d.step u) (d.rate u) := by
  obtain ⟨q,b,A,hp⟩ := d.local_patch u hu
  have hs := d.step_spec u hu
  have hd := d.lower_det u hcont hu hp hr
  have hk := d.curvature.1
  have h₀ := d.positive
  have ha : 0 < d.rate u := hs.pos
  obtain ⟨hj,hb⟩ := d.density u hr hu
  have hw : 0 < d.weight u :=
    (mul_pos (pow_pos (by positivity : 0 < 1+k*r) 3) (div_pos hj ha)).trans_le hd
  exact ⟨(d.projection_diff u hcont hu hp).1,hw,hs.step,ha,hs.near,hs.depth,
    hs.quadratic,hs.angle,hb.trans hd⟩

variable [MeasurableSpace M] [BorelSpace M]
include hcont in
theorem mass_bound (hr : RicciSign I4 M) :
    Measurable d.jac ∧ Integrable d.jac (Angle.directions 3 c) ∧
      (∫ v, d.jac v ∂Angle.directions 3 c) ≤ (∫ v, |(D₀ p v).det| ∂Angle.directions 3 c) := by
  haveI : CompactSpace ((I4).boundary M) := by
    have h : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  haveI := dim_four
  have hj := d.change hcont (fun v hv => ⟨(d.weight_estimate v hcont hr hv).1,
    (d.weight_estimate v hcont hr hv).2.1⟩)
  rw [original_mass hc c p]
  exact ⟨hj.mw,Collar.slice_mass (U:=facing c) hj (m:=3) (by simp [Space])⟩
end Level

variable [MeasurableSpace M] [BorelSpace M]

theorem inner_slices (hr : RicciSign I4 M) : innerSlices hc c p := by
  obtain ⟨K,hK,hh,h⟩ := levels hc c p hr
  refine ⟨K,hK,fun u hu => hh u (abs_pos.mp hu),?_⟩
  intro k hk
  filter_upwards [foot_continuous hc,h k hk] with r hcont hr'
  obtain ⟨d⟩ := hr'
  obtain ⟨hm,hi,he⟩ := d.mass_bound hcont hr
  refine ⟨d.jac,hm,hi,he,?_⟩
  intro u
  refine ⟨d.jac_nonneg u,?_⟩
  intro hd hL
  have hu : u ∈ selected hc c p K r := ⟨abs_pos.mp hd,hL⟩
  rw [d.jac_on u hu]
  exact ⟨d.step u,d.rate u,(d.weight_estimate u hcont hr hu).2.2⟩

end ExitCoordinates
end BoundaryArea.Four
end
