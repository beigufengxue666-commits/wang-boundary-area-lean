import BoundaryArea.SliceFrame

/-! 截面投影的 Jacobi 分量与夹角公式，内移前后的径向密度比较。 -/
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
local instance comparisonTwoY16 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem component (hu : u ∈ R₀) (hp : b.Patch A k y₀)
    {U : Space 4 → Space 4} {L : Space 4 ≃L[ℝ] Space 4}
    (hs : Seed I4 (A₀).toFlow U) (hd : HasFDerivAt U (L : Space 4 →L[ℝ] Space 4) 0)
    (hi : ∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (i j : Fin 3) :
    let e := radialSolution hc c p u hu.1
    inner ℝ (L₀ (D₁ (axis j))) (e.vec i.succ s₀) =
      (e.v.J s₀ * rotation hc c p u hu.1 L) i j := by
  intro e
  let v := (E₀).S u (axis j)
  let Z := initialCoord hc c p u hu.1 L v
  have ht := d.radius_mem u hu
  have ht' := Ioo_subset_Icc_self ht
  have h₁ := (genuine_beam hc c p u hu.1) U L hs hd hi s₀ ht (q:M) hp.src v
  have h₂ : inner ℝ v (u:Space 4) = 0 := (E₀).S_normal u _
  rw [expected,h₂,mul_zero,zero_smul,zero_add] at h₁
  obtain ⟨a,ha⟩ := (d.surface_diff u hu hp.src).2.2 (axis j)
  let T := fderiv ℝ (φ₀ ∘ (A₀).F) z₀
  have hw : L₀ (T (s₀ • v)) = e.field Z s₀ := by
    rw [show T (s₀ • v) = _ from h₁]
    exact (trivAt I4 (q:M)).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hp.src) _
  have h₃ : L₀ (T (u:Space 4)) = e.vec 0 s₀ := d.tangent_lift u hu hp
  have h₄ : D₁ (axis j) = T (s₀ • v + a • (u:Space 4)) := ha
  rw [h₄,map_add T,map_smul T a,map_add L₀,map_smul L₀,hw,h₃,
    inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp (e.ortho _ ht'),
    if_neg (Fin.succ_ne_zero i).symm,mul_zero,add_zero]
  exact e.coord ht' (e.v.J s₀ *ᵥ Z) i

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
local instance comparisonTwoY17 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem angle_projection (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    let e := radialSolution hc c p u hu.1
    let N := -L₀ v₀
    ‖N‖ = 1 ∧ inner ℝ (e.vec 0 s₀) N = d.rate u ∧
      ∀ v : Space 3, inner ℝ (L₀ (D₁ v)) N = 0 := by
  intro e N
  have hpair (v : Space 4) : inner ℝ (L₀ v) N = -fderiv ℝ b.d.depth (φ₀ y₀) v := by
    unfold N
    rw [inner_neg_right,real_inner_comm,d.lift_pair u hp,hp.grad]
  refine ⟨?_,?_,?_⟩
  · have he : inner ℝ N N = 1 := by
      unfold N
      rw [inner_neg_left,inner_neg_right,neg_neg,d.lift_pair u hp,hp.unit]
    rw [real_inner_self_eq_norm_sq] at he
    exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg N])
  · have ht : L₀ (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 4)) = e.vec 0 s₀ :=
      d.tangent_lift u hu hp
    rw [← ht,hpair,d.rate_rule u hu hp,neg_neg]
  · intro v
    rw [hpair,d.horizontal u hu hp,neg_zero]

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
local instance comparisonTwoY18 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem density (hr : RicciSign I4 M) (hu : u ∈ R₀) :
    let e := radialSolution hc c p u hu.1
    0 < (e.v.J s₀).det ∧
    |(D₀ p u).det| * (1-d.step u/ℓ₀)^3 * (β₀/d.rate u) * (1+k*r)^3 ≤
      (1+k*r)^3 * ((e.v.J s₀).det/d.rate u) := by
  intro e
  obtain ⟨hl,hb,_,_,hd⟩ := density_inward hc c p u hu.1 hr
  have hs := d.radius_mem u hu
  have ha : 0 < d.rate u := (d.step_spec u hu).pos
  have hn : 0 < |(D₀ p u).det| := abs_pos.mpr hu.1
  have hh := hd _ hs
  have hk := d.curvature.1
  have hv := d.positive
  refine ⟨lt_of_lt_of_le (mul_pos (pow_pos (div_pos hs.1 hl) 3) (mul_pos hn hb)) hh,?_⟩
  have he : 1-d.step u/ℓ₀ = s₀/ℓ₀ := by rw [radius,sub_div,div_self hl.ne']
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh ha.le) (show 0 ≤ (1+k*r)^3 by positivity))
  ring

def weight (u : Dir) : ℝ := |(d.wallDiff u).det|

theorem chart_input (hs : ContDiffAt ℝ 1 (d.coordinateMap u) a₀)
    (hp : 0 < d.weight u) : Nonempty (MetricVolume.Charts (Space 3) d.project u (d.weight u)) := by
  let L := d.wallDiff u
  have hd : L.det ≠ 0 := abs_pos.mp hp
  let T := (LinearMap.equivOfDetNeZero L.toLinearMap hd).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt (d.coordinateMap u) (T : Space 3 →L[ℝ] Space 3) a₀ :=
    hs.hasStrictFDerivAt le_rfl
  exact ⟨⟨P₀,(E₀).dst (d.project u),T,(E₀).src_mem u,(E₀).dst_mem _,(E₀).source_orth _,
    (E₀).target_orth _,ht,rfl⟩⟩

end Level

end ExitCoordinates
end BoundaryArea.Four
end
