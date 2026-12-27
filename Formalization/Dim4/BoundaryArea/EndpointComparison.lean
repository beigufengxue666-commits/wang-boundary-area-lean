import BoundaryArea.IndexCover

/-! 固定已求出的弦上矩阵。终点仅需比较正交投影与出口面积。等号拉回只用于径向曲率为零的弦。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem flat_K (v : Variation m L) (hf : ∀ s ∈ Icc 0 L, v.A s = 1)
    {s : ℝ} (hs : s ∈ Ioo 0 L) : v.K s = 0 := by
  have hv (t) (ht : t ∈ Ioo 0 L) : v.V t = 1 := by
    ext i j
    have he : (fun r => v.J r i j) =ᶠ[𝓝 t] (fun r => r * (1 : Mat m) i j) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      rw [v.jac,hf r hr]
      rfl
    have hh := (v.dJ t i j).unique
      (((hasDerivAt_id' t).mul_const _).congr_of_eventuallyEq he)
    simpa only [one_mul] using hh
  have hw : v.W s = 0 := by
    ext i j
    have he : (fun r => v.V r i j) =ᶠ[𝓝 s] (fun _ => (1 : Mat m) i j) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      rw [hv r hr]
    exact (v.dV s i j).unique ((hasDerivAt_const s _).congr_of_eventuallyEq he)
  rw [v.ode s (Ioo_subset_Icc_self hs),v.jac,hf s (Ioo_subset_Icc_self hs),
    Matrix.mul_smul,mul_one,neg_eq_zero,smul_eq_zero] at hw
  exact hw.resolve_left hs.1.ne'

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem exit_comparison {t b : ℝ} (v : Variation 3 (2*t)) {C D : Mat 3}
    (ht : 0 < t) (hb : 0 < b) (hv : v.SecondVariation)
    (hr : ∀ s ∈ Ioo 0 (2*t), 0 ≤ (v.K s).trace)
    (e : EndFrame b (v.J (2*t)) D) (hd : D.det ≠ 0) (hc : ConvexForm C) :
    (1 + e.value v C ≤ 2 / |D.det| ∧
      (1 + e.value v C = 2 / |D.det| → t = b ∧ |D.det| * b = (2*t)^3)) ∧
    (|D.det| * b = (2*t)^3 → ∀ s ∈ Ioo 0 (2*t), v.K s = 0) := by
  have hu : b ≤ 1 := by
    have h : 0 ≤ e.V ⬝ᵥ e.V := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith only [h,e.unit]
  have hreg := v.regular hv (e.blocks.regular hb hd)
  have h := v.regular_exit ht hb hu hv hr e.blocks hd
  have he : |D.det| * b = (v.J (2*t)).det := (eq_div_iff hb.ne').mp h.det
  let F := v.frame hreg
  have hF : |D.det| * b = (2*t)^3 * F.density (2*t) := by
    rw [← F.jac_det]
    unfold F
    rw [v.original_jac]
    exact he
  have hl : 0 < 2*t := by positivity
  constructor
  · apply Four.local_estimate (j:=|D.det| * b) hc ((e.jet v C hd).jet hreg hr ht hb)
      ht hb hu (abs_pos.mpr hd) rfl
    rw [hF]
    exact mul_le_of_le_one_right (pow_pos hl 3).le (F.density_le hr ⟨hl.le,le_rfl⟩)
  · intro hh s hs
    have h₁ : F.density (2*t) = 1 := by
      apply mul_left_cancel₀ (pow_pos hl 3).ne'
      rw [mul_one,← hF,hh]
    exact flat_K v (fun _ ha => F.matrix_rigid hr h₁ ha) hs

end BoundaryArea.LC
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

variable [CompactSpace M]
local instance endRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

def radialSolution (u : Dir) (h : u ∈ regularDirs D₀ p) :
    ChordJacobi (fun s => (A₀).F (s • (u:Space 4))) (2*half (p,X₀ u)) :=
  Classical.choice (regular_jacobi hc c p u h)

/-- 允许起点的横向正交基与出口图所用的基不同，面积因子必须一致。 -/
structure EndpointLink (u : Dir) (h : u ∈ regularDirs D₀ p) where
  D : Mat 3
  volume : |D.det| = |(D₀ p u).det|
  e : EndFrame (b₀ (p,X₀ u)) ((radialSolution hc c p u h).v.J (2*half (p,X₀ u))) D

/-- 仅对径向曲率恒为零的正则弦要求这个拉回度量恒等式。 -/
def FlatPull : Prop :=
  ∀ u, ∀ h : u ∈ regularDirs D₀ p,
    (∀ s ∈ Ioo 0 (2*half (p,X₀ u)), (radialSolution hc c p u h).K s = 0) →
      ∀ s ∈ Ioo 0 (2*half (p,X₀ u)), ∀ a b : Space 4,
        centerPull I4 (A₀).F (s • (u:Space 4)) a b = inner ℝ a b

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 520000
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
local instance goodRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

theorem FlatPull.good (f : FlatPull hc c p) (u : Dir) (h : u ∈ regularDirs D₀ p)
    (ha : half (p,X₀ u) = inner ℝ (u:Space 4) (c:Space 4))
    (hz : ∀ s ∈ Ioo 0 (2*half (p,X₀ u)), (radialSolution hc c p u h).K s = 0)
    (hs : ShortCharts ((I4).interior M)) : ((A₀).fan hs (Angle.unit c)).Good u := by
  let l := 2*half (p,X₀ u)
  have hl : 0 < l := (radialSolution hc c p u h).length
  have hx := (naturalCoordinates hc c).actual_hit hc c p (θ:=u) h
  have ht : l • (u:Space 4) ∈ (A₀).toFlow.D := by
    unfold l
    rw [Shot.length_eq]
    exact hx.2.1
  have he : (A₀).F (l • (u:Space 4)) = (X₀ u : M) := by
    unfold l
    rw [Shot.length_eq]
    exact hx.2.2
  have htip : tip (c:Space 4) (u:Space 4) = l • (u:Space 4) := by rw [tip,← ha]
  change (A₀).F (tip (c:Space 4) (u:Space 4)) ∉ (I4).interior M ∧
    ∀ r ∈ Icc (0:ℝ) 1, r • tip (c:Space 4) (u:Space 4) ∈ (A₀).toFlow.D ∩ (A₀).K
  rw [htip,he]
  constructor
  · change (X₀ u : M) ∈ ((I4).interior M)ᶜ
    rw [ModelWithCorners.compl_interior]
    exact (X₀ u).property
  intro r hr
  have hm := (A₀).toFlow.star_D ht hr
  refine ⟨hm,hm,?_⟩
  intro a b
  have hh : r*l ∈ Icc 0 l := ⟨mul_nonneg hr.1 hl.le,mul_le_of_le_one_left hl.le hr.2⟩
  have hG : ContinuousOn (fun t : ℝ => (A₀).G (t • (u:Space 4)) a b) (Icc 0 l) := by
    apply ((A₀).smoothMetric a b).comp (continuous_id.smul continuous_const).continuousOn
    intro t ht'
    have hw := (A₀).toFlow.star_D ht (show t/l ∈ Icc 0 1 from
      ⟨div_nonneg ht'.1 hl.le,(div_le_one hl).mpr ht'.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at hw
  rw [smul_smul]
  have hcl : r*l ∈ closure (Ioo 0 l) := by rw [closure_Ioo hl.ne]; exact hh
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine tendsto_nhds_unique_of_eventuallyEq ((hG _ hh).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds (x:=inner ℝ a b)) ?_
  filter_upwards [self_mem_nhdsWithin] with s h₁
  obtain ⟨hw,hi⟩ := beam_inside (θ:=u) (A:=A₀) hs hl ht h₁
  exact (((polarAt_full hc c p).center hw hi).2 a b).symm.trans (f u h hz s h₁ a b)

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 360000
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
local instance linkCompareTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

variable {hc c p}

def EndpointLink.value {u : Dir} {h : u ∈ regularDirs (exitMatrix hc c) p}
    (w : EndpointLink hc c p u h) : ℝ :=
  EndFrame.value (radialSolution hc c p u h).v ((height4.boundaryForm M).matrix (X₀ u)) w.e

theorem EndpointLink.compare {u : Dir} {h : u ∈ regularDirs (exitMatrix hc c) p}
    (w : EndpointLink hc c p u h) (hr : RicciSign I4 M) :
    (1 + w.value ≤ 2 / |(D₀ p u).det| ∧
      (1 + w.value = 2 / |(D₀ p u).det| →
        half (p,X₀ u) = b₀ (p,X₀ u) ∧ |(D₀ p u).det| * b₀ (p,X₀ u) = (2*half (p,X₀ u))^3)) ∧
    (|(D₀ p u).det| * b₀ (p,X₀ u) = (2*half (p,X₀ u))^3 →
      ∀ s ∈ Ioo 0 (2*half (p,X₀ u)), (radialSolution hc c p u h).K s = 0) := by
  let d := radialSolution hc c p u h
  have ht : 0 < half (p,X₀ u) := pos_of_mul_pos_right d.length (by norm_num)
  have hx : p ≠ X₀ u := by
    intro hx
    have he : dist p (X₀ u) = 0 := dist_eq_zero.mpr hx
    change 0 < dist p (X₀ u)/2 at ht
    rw [he,zero_div] at ht
    exact (lt_irrefl _ ht)
  have hb := cosine_pos hc c D₀ hx
  have hd : w.D.det ≠ 0 := by
    apply abs_pos.mp
    rw [w.volume]
    exact abs_pos.mpr h
  have hk (s) (hs : s ∈ Ioo 0 (2*half (p,X₀ u))) : 0 ≤ (d.v.K s).trace := by
    rw [d.curvature]
    exact d.trace_nonneg hr (Ioo_subset_Icc_self hs)
  have he := exit_comparison d.v ht hb (d.second hc) hk w.e hd
    ((height4.boundaryForm M).convex hc (X₀ u))
  rw [w.volume] at he
  have hK : d.v.K = d.K := d.curvature
  rw [hK] at he
  exact he

end BoundaryArea.Four
end
