import Eight.Mirror
import Eight.KernelRegular

/-! 齐次 Neumann 的移位算子像空间与坐标片中检验函数的延零。 -/
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance residualTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable [Nonempty ((I8).boundary M)]

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
theorem hom_of_pointwise (h : ∀ b : B, normalAt hc u b = 0) : Homogeneous hc u := by
  intro b
  let ψ := φ (b:M)
  let T := {y | height8.h y = 0}
  have hs : T ⊆ S := by
    rw [height8.model]
    exact fun y hy => (show height8.h y = 0 from hy).ge
  have hf := nhdsWithin_mono (ψ b) hs
  have h₁ := (covers_wall hc u b).near
  have h₂ : Tendsto ψ.symm (𝓝[T] (ψ b)) (𝓝 (b:M)) :=
    (show Tendsto ψ.symm (𝓝[S] (ψ b)) (𝓝 (b:M)) from
      (map_extChartAt_symm_nhdsWithin_range' (I:=I8) (mem_extChartAt_source (b:M))).le).mono_left hf
  filter_upwards [self_mem_nhdsWithin,h₂.eventually h₁,
    Eventually.filter_mono hf (eventually_mem_set.mpr
      (extChartAt_target_mem_nhdsWithin (I:=I8) (b:M)))] with z hz hk ht
  have hw : ψ.symm z ∈ (I8).boundary M := by
    apply (wall_chart (ψ.map_target ht)).mpr
    change ψ (ψ.symm z) 0 = 0
    rw [ψ.right_inv ht]
    exact hz
  let d : B := ⟨ψ.symm z,hw⟩
  have hq := covers_wall hc u d
  have h₃ := h d
  change wallG hc d (φ (d:M) (d:M)) _ _ = _ at h₃
  have hj : Covers u (b:M) (d:M) (wallG hc b) (u.ext b) := hk
  rw [hj.outer_move hq,hj.grad_move hq,← hj.pair hq] at h₃
  have he : φ (b:M) (d:M) = z := ψ.right_inv ht
  rw [he] at h₃
  exact h₃

def residual (L : ℝ) (u : Potential M) (x : M) := L*u.val x - lap u.val x

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
theorem residual_sum (L a b : ℝ) (u v : Potential M) (hx : x ∈ (I8).interior M) :
    residual L (combine a b u v) x = a * residual L u x + b * residual L v x := by
  unfold residual
  rw [lap_combine _ _ _ _ hx]
  simp only [combine]
  ring

def graph (L : ℝ) : Submodule ℝ (Sq (physical M)) where
  carrier := {w | ∃ u : Potential M, Homogeneous hc u ∧ w =ᵐ[physical M] residual L u}
  zero_mem' := by
    obtain ⟨u,hu,_⟩ := (Problem.image hc (physical_inside (M:=M))).zero_mem
    refine ⟨_,homogeneous_combine hc hu hu 0 0,?_⟩
    filter_upwards [physical_inside (M:=M),Lp.coeFn_zero ℝ 2 (physical M)] with y hy hz
    rw [residual_sum _ _ _ _ _ hy,zero_mul,zero_add,hz]
    rfl
  add_mem' := by
    rintro v w ⟨u,hu,hv⟩ ⟨t,ht,hw⟩
    refine ⟨_,homogeneous_combine hc hu ht 1 1,?_⟩
    filter_upwards [physical_inside (M:=M),hv,hw,Lp.coeFn_add v w] with x hx h₁ h₂ h₃
    rw [residual_sum _ _ _ _ _ hx,h₃,Pi.add_apply,h₁,h₂,one_mul,one_mul]
  smul_mem' := by
    rintro a v ⟨u,hu,hv⟩
    refine ⟨_,homogeneous_combine hc hu hu a 0,?_⟩
    filter_upwards [physical_inside (M:=M),hv,Lp.coeFn_smul a v] with x hx h₁ h₂
    rw [residual_sum _ _ _ _ _ hx,h₂,Pi.smul_apply,h₁,smul_eq_mul,zero_mul,add_zero]
end Body


end BoundaryArea.Eight
end
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core71Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat


include hc in
theorem residual_mem (L : ℝ) (u : Potential M) : MemLp (residual L u) 2 (physical M) := by
  haveI := physical_finite (M:=M)
  have hv : MemLp u.val 2 (physical M) :=
    (continuous_value hc u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hv.const_mul L).sub (lap_mem hc physical_inside u)

theorem pair_zero {L : ℝ} {y : Sq (physical M)} (hy : y ∈ (graph hc L)ᗮ)
    (u : Potential M) (hu : Homogeneous hc u) :
    Integrable (fun x => y x * residual L u x) (physical M) ∧
    (∫ x, y x*residual L u x ∂physical M) = 0 := by
  have hm := residual_mem hc L u
  let z := hm.toLp _
  have hz : z ∈ graph hc L := ⟨u,hu,hm.coeFn_toLp⟩
  refine ⟨(Lp.memLp y).integrable_mul hm,?_⟩
  have h := ((graph hc L).mem_orthogonal' _).mp hy z hz
  rw [pair] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [show z x = _ from hx]
end Body


end BoundaryArea.Eight
end
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]

namespace Body
open Neumann Problem Fermi
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p x : M} {K : Set E} {f : E → ℝ}

def island (p : M) (K : Set E) := (φ p).symm '' (K ∩ S)
def paste (p : M) (f : E → ℝ) := (φ p).source.indicator (f ∘ φ p)

omit [IsManifold I8 3 M] in
theorem island_closed (hk : IsCompact K) (ht : K ∩ S ⊆ (φ p).target) :
    IsClosed (island p K) := by
  have hs : IsClosed S := (I8).isClosed_range
  exact ((hk.inter_right hs).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono ht)).isClosed

omit [IsManifold I8 3 M] in
theorem island_chart (ht : K ∩ S ⊆ (φ p).target) (hx : x ∈ island p K) :
    x ∈ (φ p).source ∧ φ p x ∈ K := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨(φ p).map_target (ht hz),by rw [(φ p).right_inv (ht hz)]; exact hz.1⟩

omit [IsManifold I8 3 M] in
theorem paste_chart (hx : x ∈ (φ p).source) :
    paste p f =ᶠ[𝓝 x] f ∘ φ p := by
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx] with y hy
  exact indicator_of_mem hy _

omit [IsManifold I8 3 M] in
theorem paste_zero (hk : IsCompact K) (ht : K ∩ S ⊆ (φ p).target)
    (hf : ∀ z ∉ K, f z = 0) (hx : x ∉ island p K) :
    paste p f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(island_closed hk ht).isOpen_compl.mem_nhds hx] with y hy
  by_cases he : y ∈ (φ p).source
  · have hn : φ p y ∉ K := fun h => hy ⟨_,⟨h,mem_range_self _⟩,(φ p).left_inv he⟩
    exact (indicator_of_mem he _).trans (hf _ hn)
  exact indicator_of_notMem he _

theorem paste_reg (hk : IsCompact K) (ht : K ∩ S ⊆ (φ p).target)
    (hf : ∀ z ∉ K, f z = 0) (ha : ∀ z ∈ K, ContDiffAt ℝ 3 f z) :
    ContMDiff I8 𝓘(ℝ,ℝ) 3 (paste p f) := by
  intro x
  by_cases hx : x ∈ island p K
  · obtain ⟨h₁,h₂⟩ := island_chart ht hx
    exact ((contMDiffAt_iff_contDiffAt.mpr (ha _ h₂)).comp x
      (contMDiffAt_extChartAt' (I:=I8) (by rwa [extChartAt_source] at h₁))).congr_of_eventuallyEq (paste_chart h₁)
  exact contMDiffAt_const.congr_of_eventuallyEq (paste_zero hk ht hf hx)
end Body


end BoundaryArea.Eight
end
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]

namespace Body
open Neumann Problem Fermi
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable {p x : M} {K : Set E} {f : E → ℝ}

omit [IsManifold I8 3 M] in
theorem chart_rep {w : M → ℝ} (hx : x ∈ (φ p).source)
    (h : w =ᶠ[𝓝 x] f ∘ φ p) :
    f =ᶠ[𝓝[S] (φ p x)] rep w p := by
  have ht : Tendsto (φ p).symm (𝓝[S] (φ p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hx).le
  filter_upwards [ht.eventually h,extChartAt_target_mem_nhdsWithin_of_mem
    ((φ p).map_source hx)] with z hz hh
  rw [rep,Function.comp_apply,hz,Function.comp_apply,(φ p).right_inv hh]

variable [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {g : E → Form E} {u : Potential M}
    (hc : (height8.boundaryForm M).lower 1)
local instance testLocalTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem paste_cover (ht : K ∩ S ⊆ (φ p).target)
    (hg : EqOn g (metricIn I8 p) S) (hm : ∀ z ∈ K, MetricAt g z)
    (ha : ∀ z ∈ K, ContDiffAt ℝ 3 f z) (he : u.val = paste p f)
    (hx : x ∈ island p K) : Covers u p x g f := by
  obtain ⟨h₁,h₂⟩ := island_chart ht hx
  refine ⟨h₁,hg,hm _ h₂,ha _ h₂,chart_rep h₁ ?_⟩
  rw [he]; exact paste_chart h₁

theorem wall_vanish {b : B} (h : Covers u p (b:M) g f) (ha : Flat.Cut g f (φ p b)) :
    normalAt hc u b = 0 := by
  have hk := covers_wall hc u b
  change wallG hc b (φ (b:M) (b:M)) _ _ = _
  rw [h.outer_move hk,h.grad_move hk,← h.pair hk,h.atPoint.pos.symm,grad_eq h.atPoint.pos,
    outer,map_neg,ha.2 ((wall_chart h.source).mp b.property),neg_zero]

theorem wall_off {b : B} (h : u.val =ᶠ[𝓝 (b:M)] fun _ => 0) :
    normalAt hc u b = 0 := by
  have hj := covers_wall hc u b
  have hx : Covers u (b:M) (b:M) (wallG hc b) (fun _ => 0) :=
    ⟨hj.source,hj.metric,hj.atPoint,contDiffAt_const,chart_rep hj.source h⟩
  exact wall_vanish hc hx ⟨contDiffAt_const,fun _ => by simp⟩

theorem lap_off (h : u.val =ᶠ[𝓝 x] fun _ => 0) (hi : x ∈ (I8).interior M) :
    lap u.val x = 0 := by
  have hj := covers_inside u hi
  have hx : Covers u x x (metricIn I8 x) (fun _ => 0) :=
    ⟨hj.source,hj.metric,hj.atPoint,contDiffAt_const,chart_rep hj.source h⟩
  change divAt _ _ (grad _ _) _ = _
  rw [hx.div_move hj]
  have h₀ : grad (metricIn I8 x) (fun _ => 0) = fun _ => 0 := by
    funext t; simp [grad]
  rw [h₀]
  simp [divAt,field,Neumann.nabla]
end Body


end BoundaryArea.Eight
end
