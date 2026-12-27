import BoundaryArea.SliceImplicit

/-! 截面上的真实位置微分，垂足图的度量公式，以及切向恒等式。 -/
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
local instance comparisonTwoY8 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

include hc c in
theorem chart_on_patch {f : Space 3 → (I4).boundary M} {a : Space 3} {q : M}
    (hp : (f a:M) ∈ (extChartAt I4 q).source)
    (hf : ContinuousAt f a)
    (hs : ContDiffAt ℝ 1 (fun y => extChartAt I4 q (f y:M)) a) :
    let X := (E₀).dst (f a) ∘ f
    let Y := fun y => extChartAt I4 q (f y:M)
    ContDiffAt ℝ 1 X a ∧ ∀ v : Space 3, ‖fderiv ℝ X a v‖^2 =
      metricIn I4 q (Y a) (fderiv ℝ Y a v) (fderiv ℝ Y a v) := by
  intro X Y
  let x := f a
  let U := extChartAt I4 q
  let V := extChartAt I4 (x:M)
  let A := tangentCoordChange I4 q (x:M) (x:M)
  let G := V ∘ U.symm
  have hx : (x:M) ∈ V.source := mem_extChartAt_source _
  have h₀ : ContinuousAt (fun y => (f y:M)) a := continuous_subtype_val.continuousAt.comp hf
  have he : rawChart x ∘ f =ᶠ[𝓝 a] G ∘ Y := by
    filter_upwards [h₀.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with y hy
    simp only [rawChart,G,Y,V,U,Function.comp_apply,(extChartAt I4 q).left_inv hy]
  have hd : HasFDerivAt (rawChart x ∘ f) (A.comp (fderiv ℝ Y a)) a := by
    have h := hasFDerivWithinAt_tangentCoordChange ⟨hp,hx⟩
    exact (h.comp_hasFDerivAt (t:=range I4) a (hs.differentiableAt le_rfl).hasFDerivAt
      (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq he
  have hr : ContDiffAt ℝ 1 (rawChart x ∘ f) a := by
    have ht : ContDiffWithinAt ℝ 1 G (range I4) (Y a) := (change_smooth hp hx).of_le (by norm_num)
    have hh : ContDiffWithinAt ℝ 1 (G ∘ Y) univ a :=
      ht.comp a hs.contDiffWithinAt (fun y _ => mem_range_self _)
    exact (contDiffWithinAt_univ.mp hh).congr_of_eventuallyEq he
  have hw : ContDiffAt ℝ 1 X a := by
    obtain ⟨T,hT⟩ := (E₀).project x
    exact (T.contDiff.comp_contDiffAt a hr).congr_of_eventuallyEq (hf.eventually hT)
  refine ⟨hw,?_⟩
  intro v
  obtain ⟨L,hL,hl⟩ := model_orth hc c x
  have hg := chart_inner hL ((E₀).target_orth x) (a:=f) (z:=a) rfl hf
    (L.hasFDerivAt.comp _ hd) (hw.differentiableAt le_rfl).hasFDerivAt v v
  have hm := metric_center I4 (x:M) ((coframe I4 (x:M)).symm (A (fderiv ℝ Y a v)))
    ((coframe I4 (x:M)).symm (A (fderiv ℝ Y a v)))
  rw [ContinuousLinearEquiv.apply_symm_apply,hl] at hm
  rw [← real_inner_self_eq_norm_sq]
  exact hg.symm.trans (hm.symm.trans (metric_change hp hx _ _).symm)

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
local instance comparisonTwoY9 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def location (v : Dir) := d.radius v • (v:Space 4)

theorem location_diff (hu : u ∈ R₀) :
    let X := d.location ∘ (P₀).symm
    ContDiffAt ℝ 1 X a₀ ∧ X a₀ = z₀ ∧ ∀ v : Space 3, ∃ a : ℝ,
      fderiv ℝ X a₀ v = s₀ • ((E₀).S u v) + a • (u:Space 4) := by
  intro X
  let P := P₀
  let W := fun a => (P.symm a : Space 4)
  have hl : P.symm (P u) = u := P.left_inv ((E₀).src_mem u)
  have hw : W a₀ = (u:Space 4) := congrArg Subtype.val hl
  obtain ⟨τ,hτ,h₁,h₂⟩ := d.radial_implicit u hu
  have hp : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht := (P.continuousAt_symm (P.map_source ((E₀).src_mem u))).tendsto
    rwa [hl] at ht
  have hs : ContDiffAt ℝ 1 W a₀ := (E₀).smooth u
  have hh : ContDiffAt ℝ 1 τ (W a₀) := hw.symm ▸ hτ
  have ht := hh.comp a₀ hs
  have he : X =ᶠ[𝓝 a₀] (fun a => τ (W a) • W a) := by
    filter_upwards [hp.eventually h₂] with a ha
    exact congrArg (fun s => s • W a) ha.symm
  have ha : τ (W a₀) = s₀ := by rw [hw,h₁]
  refine ⟨(ht.smul hs).congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.eq_of_nhds,ha,hw]
  · intro v
    let L := fderiv ℝ (τ ∘ W) a₀
    have hv := ((ht.differentiableAt le_rfl).hasFDerivAt.smul ((E₀).S_deriv u)).congr_of_eventuallyEq he
    refine ⟨L v,?_⟩
    rw [hv.fderiv]
    change τ (W a₀) • (E₀).S u v + L v • W a₀ = _
    rw [ha,hw]

theorem point_cont (hu : u ∈ R₀) : ContinuousAt d.point u := by
  obtain ⟨z,b,_,hp⟩ := d.local_patch u hu
  obtain ⟨hf,_⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  obtain ⟨τ,hτ,h₁,h₂⟩ := d.radial_implicit u hu
  have hs : ContinuousAt (fun v : Dir => τ v) u :=
    hτ.continuousAt.comp continuous_subtype_val.continuousAt
  have hd : ContinuousAt d.radius u := hs.congr_of_eventuallyEq (h₂.mono fun _ h => h.symm)
  exact hf.tendsto.comp (hd.smul continuous_subtype_val.continuousAt).tendsto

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
local instance comparisonTwoY10 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def surfaceMap (u : Dir) (q : M) :=
  extChartAt I4 q ∘ d.point ∘ ((E₀).src u).symm
def surfaceDiff (u : Dir) (q : M) := fderiv ℝ (d.surfaceMap u q) ((E₀).src u u)
def onWall (u : Dir) := d.project ∘ ((E₀).src u).symm
def coordinateMap (u : Dir) := (E₀).dst (d.project u) ∘ d.onWall u
def wallDiff (u : Dir) := fderiv ℝ (d.coordinateMap u) ((E₀).src u u)

theorem surface_diff (hu : u ∈ R₀) {q : M} (hp : y₀ ∈ (extChartAt I4 q).source) :
    ContDiffAt ℝ 1 (d.surfaceMap u q) a₀ ∧ d.surfaceMap u q a₀ = extChartAt I4 q y₀ ∧
    ∀ v : Space 3, ∃ a : ℝ, d.surfaceDiff u q v =
      fderiv ℝ (extChartAt I4 q ∘ (A₀).F) z₀ (s₀ • ((E₀).S u v) + a • (u:Space 4)) := by
  let X := d.location ∘ (P₀).symm
  let G := extChartAt I4 q ∘ (A₀).F
  obtain ⟨hs,he,hz⟩ := d.location_diff u hu
  have hd : ContDiffAt ℝ 1 G z₀ := (interior_germ hc c p u hu.1 (d.radius_mem u hu) hp).2
  have hg : ContDiffAt ℝ 1 G (X a₀) := by rw [show X a₀ = z₀ from he];exact hd
  refine ⟨hg.comp _ hs,congrArg G he,?_⟩
  intro v
  obtain ⟨a,ha⟩ := hz v
  refine ⟨a,?_⟩
  change fderiv ℝ (G ∘ X) a₀ v = _
  rw [((hg.differentiableAt le_rfl).hasFDerivAt.comp a₀
    (hs.differentiableAt le_rfl).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,show X a₀ = z₀ from he,ha]

variable (hcont : ∀ y : M, footM y ∈ (I4).boundary M → depthM y = r → ContinuousAt footM y)
include hcont in
theorem project_cont (hu : u ∈ R₀) : ContinuousAt d.project u := by
  have hp := hcont _ (d.wall u hu) (d.step_spec u hu).target
  have hd : ContinuousAt (fun v => (d.project v : M)) u :=
    (hp.comp (d.point_cont u hu)).congr_of_eventuallyEq
      (by filter_upwards [(selected_open hc c p K r).mem_nhds hu] with v hv
          exact d.project_eq v hv)
  unfold ContinuousAt
  conv => rhs;rw [nhds_subtype_eq_comap]
  rw [tendsto_comap_iff]
  exact hd.tendsto

theorem param_limit : Tendsto (P₀).symm (𝓝 a₀) (𝓝 u) := by
  have hh := ((P₀).continuousAt_symm ((P₀).map_source ((E₀).src_mem u))).tendsto
  rwa [(P₀).left_inv ((E₀).src_mem u)] at hh

theorem point_limit (hu : u ∈ R₀) : Tendsto (d.point ∘ (P₀).symm) (𝓝 a₀) (𝓝 y₀) :=
  (d.point_cont u hu).tendsto.comp (param_limit (hc:=hc) (c:=c) u)

theorem horizontal (hu : u ∈ R₀) {q : (I4).boundary M} {b : WallTube q} {A : ℝ}
    (hp : b.Patch A k y₀) (v : Space 3) :
    fderiv ℝ b.d.depth (extChartAt I4 (q:M) y₀) (d.surfaceDiff u q v) = 0 := by
  obtain ⟨hs,he,_⟩ := d.surface_diff u hu hp.src
  have hd : DifferentiableAt ℝ b.d.depth (d.surfaceMap u q a₀) := by
    rw [he];exact hp.smooth.differentiableAt (by norm_num)
  have hg : b.d.depth ∘ d.surfaceMap u q =ᶠ[𝓝 a₀] (fun _ => r) := by
    filter_upwards [(d.point_limit u hu).eventually hp.depth,
      (param_limit (hc:=hc) (c:=c) u).eventually ((selected_open hc c p K r).eventually_mem hu)] with x hx hh
    exact hx.symm.trans (d.step_spec _ hh).target
  have hi := (hd.hasFDerivAt.comp a₀ (hs.differentiableAt le_rfl).hasFDerivAt).congr_of_eventuallyEq hg.symm
  rw [he] at hi
  exact DFunLike.congr_fun (hi.unique (hasFDerivAt_const r a₀)) v

end Level

end ExitCoordinates
end BoundaryArea.Four
end
