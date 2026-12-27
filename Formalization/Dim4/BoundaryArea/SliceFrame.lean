import BoundaryArea.SliceDifferential

/-! 在真实切空间内核对垂足的微分、深度导数与单位切向量。 -/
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
local instance comparisonTwoY13 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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
theorem projection_diff (hu : u ∈ R₀) {q : (I4).boundary M} {b : WallTube q} {A : ℝ}
    (hp : b.Patch A k y₀) :
    ContDiffAt ℝ 1 (d.coordinateMap u) a₀ ∧
    ∀ v : Space 3, (1+k*r)^2 * b.g (extChartAt I4 (q:M) y₀)
        (d.surfaceDiff u q v) (d.surfaceDiff u q v) ≤ ‖d.wallDiff u v‖^2 := by
  let f := d.onWall u
  let Y := fun y => extChartAt I4 (q:M) (f y:M)
  have he : f a₀ = d.project u := congrArg d.project ((P₀).left_inv ((E₀).src_mem u))
  have ht : (f a₀ : M) = footM y₀ := (congrArg Subtype.val he).trans (d.project_eq u hu)
  have hf : ContinuousAt f a₀ := by
    unfold ContinuousAt
    rw [he]
    exact (d.project_cont u hcont hu).tendsto.comp (param_limit (hc:=hc) (c:=c) u)
  have hsrc : (f a₀ : M) ∈ (extChartAt I4 (q:M)).source := ht.symm ▸ hp.foot_src
  obtain ⟨hs,hy,_⟩ := d.surface_diff u hu hp.src
  have hd : ContDiffAt ℝ 1 b.d.foot (d.surfaceMap u q a₀) := by
    rw [hy];exact hp.smoothFoot.of_le (by norm_num)
  have eg : Y =ᶠ[𝓝 a₀] b.d.foot ∘ d.surfaceMap u q := by
    filter_upwards [(d.point_limit u hu).eventually hp.foot,
      (param_limit (hc:=hc) (c:=c) u).eventually ((selected_open hc c p K r).eventually_mem hu)]
        with x hx hh
    exact (congrArg (extChartAt I4 (q:M)) (d.project_eq _ hh)).trans hx
  have hY : ContDiffAt ℝ 1 Y a₀ := (hd.comp a₀ hs).congr_of_eventuallyEq eg
  obtain ⟨hc',hn⟩ := chart_on_patch hc c (f:=f) hsrc hf hY
  rw [he] at hc' hn
  refine ⟨hc',?_⟩
  intro v
  have hV := hn v
  have H : fderiv ℝ Y a₀ =
      (fderiv ℝ b.d.foot (extChartAt I4 (q:M) y₀)).comp (d.surfaceDiff u q) := by
    rw [eg.fderiv_eq,((hd.differentiableAt le_rfl).hasFDerivAt.comp a₀
      (hs.differentiableAt le_rfl).hasFDerivAt).fderiv,hy];rfl
  have he' : ‖d.wallDiff u v‖^2 = metricIn I4 (q:M) (Y a₀) (fderiv ℝ Y a₀ v) (fderiv ℝ Y a₀ v) := hV
  have h₀ : depthM y₀ = r := (d.step_spec u hu).target
  have hZ := hp.expand _ (d.horizontal u hu hp v)
  rw [h₀,b.ext (show extChartAt I4 (q:M) (footM y₀) ∈ range I4 from mem_range_self _)] at hZ
  rw [he',H,show Y a₀ = extChartAt I4 (q:M) (footM y₀) from congrArg (extChartAt I4 (q:M)) ht]
  exact hZ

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
local instance comparisonTwoY14 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem lift_pair (hp : b.Patch A k y₀) (v w : Space 4) :
    inner ℝ (L₀ v) (L₀ w) = b.g (φ₀ y₀) v w := by
  rw [b.ext (show φ₀ y₀ ∈ range I4 from mem_range_self _),metricIn,
    (φ₀).left_inv hp.src,metricAtPoint_apply]
  
theorem rate_rule (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    fderiv ℝ b.d.depth (φ₀ y₀)
      (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 4)) = -d.rate u := by
  obtain ⟨ht,hg⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  have he : depthM ∘ (A₀).F =ᶠ[𝓝 z₀] b.d.depth ∘ (φ₀ ∘ (A₀).F) := ht.eventually hp.depth
  have hh : DifferentiableAt ℝ b.d.depth ((φ₀ ∘ (A₀).F) z₀) := hp.smooth.differentiableAt (by norm_num)
  have hf := d.slope_at u hu
  rw [he.fderiv_eq,(hh.hasFDerivAt.comp z₀ (hg.differentiableAt le_rfl).hasFDerivAt).fderiv] at hf
  exact hf


theorem tangent_lift (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    L₀ (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 4)) =
      (radialSolution hc c p u hu.1).vec 0 s₀ := by
  let j := radialSolution hc c p u hu.1
  have hs := d.radius_mem u hu
  have ht := Ioo_subset_Icc_self hs
  have hd := interior_germ hc c p u hu.1 hs hp.src
  have hv : HasDerivAt (fun t : ℝ => t • (u:Space 4)) (u:Space 4) s₀ := by
    simpa only [one_smul] using (hasDerivAt_id' s₀).smul_const (u:Space 4)
  have he : HasDerivAt (φ₀ ∘ (fun s : ℝ => (A₀).F (s • (u:Space 4))))
      (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 4)) s₀ :=
    (hd.2.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s₀ hv
  have h₀ := uniqueDiffOn_Icc j.length s₀ ht
  have hm := (segment_model hc j.length j.unit j.inside ht).derivative ht
  have hx : (fun s : ℝ => (A₀).F (s • (u:Space 4))) s₀ ∈ (φ₀).source := hp.src
  have ht' : alongChart I4 (fun s : ℝ => (A₀).F (s • (u:Space 4))) (q:M) (j.vec 0) s₀ =
      fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 4) := by
    rw [← he.hasDerivWithinAt.derivWithin h₀,← velocity_components hx (j.unit.cont _ ht) h₀ hm]
    unfold alongChart
    rw [j.tangent]
    rfl
  rw [← ht']
  exact (trivAt I4 (q:M)).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hx) _

end Level

end ExitCoordinates
end BoundaryArea.Four
end
