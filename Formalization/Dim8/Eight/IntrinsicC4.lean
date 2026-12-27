import Eight.LocalConstant
import Eight.Fourth

/-! 利用半空间图的内部开凸集和全支撑体积，把局部常数拼成全局常数。该常数是所求的 C⁴ 代表元。 -/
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

def chart_ball (p : M) (r : ℝ) : Set M :=
  (φ p).source ∩ (φ p) ⁻¹' ball (φ p p) r

omit [IsManifold I8 3 M] in
theorem chart_ball_open (p : M) (r : ℝ) : IsOpen (chart_ball p r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((isOpen_extChartAt_source p).mem_nhds hx.1)
    ((continuousAt_extChartAt' hx.1).preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))

theorem chart_ball_image {r : ℝ} (ht : ball (φ p p) r ∩ S ⊆ (φ p).target) :
    φ p '' (chart_ball p r ∩ (I8).interior M) = ball (φ p p) r ∩ interior S := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.1.2,interior_chart hx.1.1 hx.2⟩
  intro hz
  have hh := ht ⟨hz.1,interior_subset hz.2⟩
  have hv := (φ p).map_target hh
  have hb : φ p ((φ p).symm z) ∈ ball (φ p p) r := by rw [(φ p).right_inv hh];exact hz.1
  exact ⟨_,⟨⟨hv,hb⟩,chart_interior hv (by rw [(φ p).right_inv hh];exact hz.2)⟩,(φ p).right_inv hh⟩

theorem chart_small (p : M) (V : Set M) (hv : V ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ W ⊆ (φ p).source ∧
      IsOpen (φ p '' (W ∩ (I8).interior M)) ∧
      Convex ℝ (φ p '' (W ∩ (I8).interior M)) ∧
      (φ p '' (W ∩ (I8).interior M)).Nonempty := by
  have h : Tendsto (φ p).symm (𝓝[S] (φ p p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range' (mem_extChartAt_source p)).le
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I:=I8) p) (h hv))
  have hm : ball (φ p p) r ∩ S ⊆ (φ p).target := fun _ hx => (ht hx).1
  have hs : chart_ball p r ⊆ V := by
    intro x hx
    have hj : (φ p).symm (φ p x) ∈ V := (ht ⟨hx.2,mem_range_self _⟩).2
    rwa [(φ p).left_inv hx.1] at hj
  refine ⟨_,chart_ball_open p r,⟨mem_extChartAt_source _,mem_ball_self hr⟩,hs,inter_subset_left,?_⟩
  rw [chart_ball_image hm]
  exact ⟨isOpen_ball.inter isOpen_interior,(convex_ball _ _).inter (I8).convex_range.interior,
    mem_closure_iff_nhds.mp ((I8).range_subset_closure_interior
      (show φ p p ∈ S from mem_range_self _)) _ (ball_mem_nhds _ hr)⟩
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
local instance core110Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

variable [IsManifold I8 ∞ M]
variable {y : Sq (physical M)}

theorem local_value (hy : Ann hc y) (p : M) :
    ∃ (W : Set M) (c : ℝ), IsOpen W ∧ p ∈ W ∧ ∀ᵐ x ∂physical M, x ∈ W → y x = c := by
  obtain ⟨g,he,hg,_⟩ := metric_germ_six p
  obtain ⟨r,U,_,hu,_,hh⟩ := chart_compare hc hg he
  let C := ‖g (φ p p)‖ + 1
  have ht := (continuousAt_extChartAt (I:=I8) p).tendsto
  have hv : ∀ᶠ z in 𝓝 (φ p p), ‖g z‖ < C := by
    filter_upwards [hg.smooth.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (g (φ p p)) zero_lt_one)] with z hz
    have hl : ‖g z - g (φ p p)‖ < 1 := by
      exact (dist_eq_norm (g z) (g (φ p p))).symm.trans_lt hz
    have hm := norm_add_le (g z - g (φ p p)) (g (φ p p))
    rw [sub_add_cancel] at hm
    unfold C
    linarith
  have h : ∀ᶠ x in 𝓝 p, x ∈ U ∧ MetricAt g (φ p x) ∧ ‖g (φ p x)‖ ≤ C := by
    filter_upwards [hu,ht.eventually hg.eventually,ht.eventually hv] with x hx hm hn
    exact ⟨hx,hm,hn.le⟩
  obtain ⟨W,hw,hw',hs,hp,ho,hk,_⟩ := chart_small p _ h
  let V := W ∩ (I8).interior M
  have hm : Compare (physical M) V (φ p) r :=
    hh.mono (fun x hx => ⟨(hs hx.1).1,hx.2⟩) le_rfl
  have hv : MeasurableSet V := (hw.inter interior_open).measurableSet
  obtain ⟨c,hc'⟩ := single_patch hc hy hv (fun x hx => ⟨hp hx.1,hx.2⟩)
    ho hk hm he (fun x hx => (hs hx.1).2.1) (C:=C) (fun x hx => (hs hx.1).2.2)
    (by unfold C; positivity)
  refine ⟨W,c,hw,hw',?_⟩
  filter_upwards [physical_inside (M:=M),(ae_restrict_iff' hv).mp hc'] with x hx heq hW
  exact heq ⟨hW,hx⟩

omit [Nonempty ((I8).boundary M)] [IsManifold I8 ∞ M] in
include hc in
theorem positive_open {V : Set M} (hv : IsOpen V) (hn : V.Nonempty) : 0 < physical M V := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨g,he,hg,_⟩ := metric_germ_six p
  obtain ⟨r,U,_,hu,_,hh⟩ := chart_compare hc hg he
  obtain ⟨W,hw,_,hs,_,ho,_,h'⟩ := chart_small p _ (inter_mem hu (hv.mem_nhds hp))
  have hm := hh.upper _ (hw.inter interior_open).measurableSet
    (fun x hx => ⟨(hs hx.1).1,hx.2⟩)
  have hl := (ho.measure_pos volume h').trans_le hm
  have h₁ : 0 < physical M (W ∩ (I8).interior M) := by
    by_contra! hq
    rw [nonpos_iff_eq_zero.mp hq, mul_zero] at hl
    exact lt_irrefl _ hl
  exact h₁.trans_le (measure_mono (fun x hx => (hs hx.1).2))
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
local instance connectTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

variable [IsManifold I8 ∞ M]
variable {y : Sq (physical M)}

variable [PreconnectedSpace M]
theorem orthogonal_constant (hy : Ann hc y) : ∃ c : ℝ, ∀ᵐ x ∂physical M, y x = c := by
  classical
  choose W c ho hw he using local_value hc hy
  have hconst {x z : M} (hz : z ∈ W x) : c z = c x := by
    by_contra hn
    have hp := positive_open hc ((ho x).inter (ho z)) ⟨z,hz,hw z⟩
    have h₀ : ∀ᵐ t ∂physical M, t ∉ W x ∩ W z := by
      filter_upwards [he x,he z] with t h₁ h₂ ht
      exact hn ((h₂ ht.2).symm.trans (h₁ ht.1))
    have hne := ae_iff.mp h₀
    simp only [not_not] at hne
    exact hp.ne' hne
  have hl : IsLocallyConstant c := by
    intro A
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(ho x).mem_nhds (hw x)] with z hz
    exact show c z ∈ A from (hconst hz).symm ▸ (show c x ∈ A from hx)
  obtain ⟨p⟩ := (inferInstance : Nonempty B)
  refine ⟨c p,?_⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover W ho (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  have hk : ∀ᵐ x ∂physical M, ∀ i ∈ J, x ∈ W i → y x = c i :=
    (eventually_all_finset _).mpr fun i _ => he i
  filter_upwards [hk] with x hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  exact (hx i hi hi').trans (hl.apply_eq_of_preconnectedSpace i p)
end Body


end BoundaryArea.Eight
end
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance kernelTwoC : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem Body
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)] [PreconnectedSpace M]
variable {k : ℝ}

theorem intrinsic_C4 (hc : (height8.boundaryForm M).lower 1) : C4Kernel hc := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro y hy
  obtain ⟨a,ha⟩ := Body.orthogonal_constant hc (y:=y) hy
  exact ⟨fun _ => a,contMDiff_const,ha⟩

theorem scaledC4_of_metric (hk : 0 < k) : scaledC4 M hk := by
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact fun hc => intrinsic_C4 hc

end BoundaryArea.Eight
end
