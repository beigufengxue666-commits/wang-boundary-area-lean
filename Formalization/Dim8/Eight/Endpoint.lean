import Eight.Variation


attribute [local irreducible] Matrix.detRowAlternating

/-! ## IndexCover -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 将 CoveredScan 的满测积分论证拆到数值估计和等号所需的 Good 方向，不再要求全局曲线族。 -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 8) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

structure IndexCover (c : Dir)
    (b : I.boundary M × I.boundary M → ℝ) (p : I.boundary M) where
  flow : Polar (Space 8) p
  X : Dir → I.boundary M
  D : Dir → Mat 7
  localMap : MetricVolume.RegularMap (Space 7) X (fun u => |(D u).det|) {u | (D u).det ≠ 0}
  inward : {u | (D u).det ≠ 0} ⊆ facing c
  full : ∀ᵐ x ∂surface (I.boundary M), x ∈ X '' {u | (D u).det ≠ 0}
  reverse : ∀ u, (D u).det ≠ 0 → b (X u,p) = inner ℝ (u:Space 8) (c:Space 8)
  rigid : ∀ u, (D u).det ≠ 0 → half (p,X u) = inner ℝ (u:Space 8) (c:Space 8) →
    |(D u).det| * b (p,X u) = (2 * half (p,X u))^7 →
    ∀ hs : ShortCharts (I.interior M), (flow.fan hs (Angle.unit c)).Good u

variable {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

def IndexCover.J (s : IndexCover c b p) (u : Dir) := |(s.D u).det| * b (p,s.X u)

theorem IndexCover.at_endpoint (s : IndexCover c b p) (u : Dir) (hu : (s.D u).det ≠ 0) :
    HasChart (s.X u) := by
  obtain ⟨q⟩ := s.localMap.charts u hu
  exact ⟨q.Q,q.hq⟩

theorem IndexCover.extend_angle (s : IndexCover c b p)
    {T : Set (I.boundary M)} (hd : Dense T) (ht : ∀ x ∈ T, HasChart x → half (p,x) = b (x,p))
    (u : Dir) (hu : (s.D u).det ≠ 0) :
    half (p,s.X u) = inner ℝ (u:Space 8) (c:Space 8) := by
  by_contra hn
  let U := {v : Dir | (s.D v).det ≠ 0} ∩
    {v | half (p,s.X v) ≠ inner ℝ (v:Space 8) (c:Space 8)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hc := s.localMap.differential.cf v hv.1
    have ha : ContinuousAt (fun z => half (p,s.X z)) v :=
      (continuousAt_const.dist hc).div_const _
    have hi : ContinuousAt (fun z : Dir => inner ℝ (z:Space 8) (c:Space 8)) v :=
      continuous_subtype_val.continuousAt.inner continuousAt_const
    have hne : {z : ℝ × ℝ | z.1 ≠ z.2} ∈ 𝓝 (half (p,s.X v),inner ℝ (v:Space 8) (c:Space 8)) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hv.2
    exact inter_mem (s.localMap.op.mem_nhds hv.1) ((ha.tendsto.prodMk_nhds hi.tendsto) hne)
  have him := s.localMap.open_image ho inter_subset_left
  have hx := him.mem_nhds (mem_image_of_mem s.X (show u ∈ U from ⟨hu,hn⟩))
  obtain ⟨_,⟨v,hv,rfl⟩,hy⟩ := (mem_closure_iff_nhds.mp (hd (s.X u))) _ hx
  exact hv.2 ((ht _ hy (s.at_endpoint v hv.1)).trans (s.reverse v hv.1))
end BoundaryArea.Eight
end
end

/-! ## EndpointComparison -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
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

theorem exit_comparison {t b : ℝ} (v : Variation 7 (2*t)) {D : Mat 7}
    (ht : 0 < t) (hb : 0 < b) (hv : v.SecondVariation)
    (hr : ∀ s ∈ Ioo 0 (2*t), 0 ≤ (v.K s).trace)
    (e : EndFrame b (v.J (2*t)) D) (hd : D.det ≠ 0) :
    (|D.det| * b = (2*t)^7 → ∀ s ∈ Ioo 0 (2*t), v.K s = 0) := by
  have hu : b ≤ 1 := by
    have h : 0 ≤ e.V ⬝ᵥ e.V := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith only [h,e.unit]
  have hreg := v.regular hv (e.blocks.regular hb hd)
  have h := v.regular_exit ht hb hu hv hr e.blocks hd
  have he : |D.det| * b = (v.J (2*t)).det := (eq_div_iff hb.ne').mp h.det
  let F := v.frame hreg
  have hF : |D.det| * b = (2*t)^7 * F.density (2*t) := by
    rw [← F.jac_det]
    unfold F
    rw [v.original_jac]
    exact he
  have hl : 0 < 2*t := by positivity
  intro hh s hs
  have h₁ : F.density (2*t) = 1 := by
      apply mul_left_cancel₀ (pow_pos hl 7).ne'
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
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance endRegTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

def radialSolution (u : Dir) (h : u ∈ regularDirs D₀ p) :
    ChordJacobi (fun s => (A₀).F (s • (u:Space 8))) (2*half (p,X₀ u)) :=
  Classical.choice (regular_jacobi hc c p u h)

/-- 允许起点的横向正交基与出口图所用的基不同，面积因子必须一致。 -/
structure EndpointLink (u : Dir) (h : u ∈ regularDirs D₀ p) where
  D : Mat 7
  volume : |D.det| = |(D₀ p u).det|
  e : EndFrame (b₀ (p,X₀ u)) ((radialSolution hc c p u h).v.J (2*half (p,X₀ u))) D

/-- 仅对径向曲率恒为零的正则弦要求这个拉回度量恒等式。 -/
def FlatPull : Prop :=
  ∀ u, ∀ h : u ∈ regularDirs D₀ p,
    (∀ s ∈ Ioo 0 (2*half (p,X₀ u)), (radialSolution hc c p u h).K s = 0) →
      ∀ s ∈ Ioo 0 (2*half (p,X₀ u)), ∀ a b : Space 8,
        centerPull I8 (A₀).F (s • (u:Space 8)) a b = inner ℝ a b

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance goodRegTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

theorem FlatPull.good (f : FlatPull hc c p) (u : Dir) (h : u ∈ regularDirs D₀ p)
    (ha : half (p,X₀ u) = inner ℝ (u:Space 8) (c:Space 8))
    (hz : ∀ s ∈ Ioo 0 (2*half (p,X₀ u)), (radialSolution hc c p u h).K s = 0)
    (hs : ShortCharts ((I8).interior M)) : ((A₀).fan hs (Angle.unit c)).Good u := by
  let l := 2*half (p,X₀ u)
  have hl : 0 < l := (radialSolution hc c p u h).length
  have hx := (naturalCoordinates hc c).actual_hit hc c p (θ:=u) h
  have ht : l • (u:Space 8) ∈ (A₀).toFlow.D := by
    unfold l
    rw [Shot.length_eq]
    exact hx.2.1
  have he : (A₀).F (l • (u:Space 8)) = (X₀ u : M) := by
    unfold l
    rw [Shot.length_eq]
    exact hx.2.2
  have htip : tip (c:Space 8) (u:Space 8) = l • (u:Space 8) := by rw [tip,← ha]
  change (A₀).F (tip (c:Space 8) (u:Space 8)) ∉ (I8).interior M ∧
    ∀ r ∈ Icc (0:ℝ) 1, r • tip (c:Space 8) (u:Space 8) ∈ (A₀).toFlow.D ∩ (A₀).K
  rw [htip,he]
  constructor
  · change (X₀ u : M) ∈ ((I8).interior M)ᶜ
    rw [ModelWithCorners.compl_interior]
    exact (X₀ u).property
  intro r hr
  have hm := (A₀).toFlow.star_D ht hr
  refine ⟨hm,hm,?_⟩
  intro a b
  have hh : r*l ∈ Icc 0 l := ⟨mul_nonneg hr.1 hl.le,mul_le_of_le_one_left hl.le hr.2⟩
  have hG : ContinuousOn (fun t : ℝ => (A₀).G (t • (u:Space 8)) a b) (Icc 0 l) := by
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

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance linkCompareTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

variable {hc c p}

theorem EndpointLink.compare {u : Dir} {h : u ∈ regularDirs (exitMatrix hc c) p}
    (w : EndpointLink hc c p u h) (hr : RicciSign I8 M) :
    (|(D₀ p u).det| * b₀ (p,X₀ u) = (2*half (p,X₀ u))^7 →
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
  rw [w.volume] at he
  have hK : d.v.K = d.K := d.curvature
  rw [hK] at he
  exact he

end BoundaryArea.Eight
end
end

/-! ## IndexArea -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维归一化面积上界和等号刚性的条件定理。全弦的平行移动与指标型从度量构造。 -/
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance linkRegTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

variable (W : ∀ u, ∀ h : u ∈ regularDirs (exitMatrix hc c) p, EndpointLink hc c p u h)

variable [MeasurableSpace M] [BorelSpace M]

def comparisonCover (hr : RicciSign I8 M) (f : FlatPull hc c p) : IndexCover c b₀ p where
  flow := A₀
  X := X₀
  D := D₀ p
  localMap := (naturalCoordinates hc c).actual_map hc c p
  inward := (naturalCoordinates hc c).actual_inward hc c p
  full := (naturalCoordinates hc c).full hc c p
  reverse := fun _ h => reverse_cosine hc c D₀ ((naturalCoordinates hc c).injective hc c p) h
  rigid := fun u h ha he => FlatPull.good hc c p f u h ha (((W u h).compare hr) he)
end BoundaryArea.Eight
end
end

/-! ## ProjectionBlock -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 两组真实标架的终点投影、初始基变换与 Gram 行列式。 -/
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

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 8 → E} {Z : Fin 7 → E}

theorem resolution (hd : Module.finrank ℝ E = 8) (hc : Orthonormal ℝ C) (x y : E) :
    ∑ i, inner ℝ x (C i) * inner ℝ y (C i) = inner ℝ x y := by
  have h : ∑ i, inner ℝ x (C i) • C i = x := by
    apply frame_ext hc hd
    intro j
    rw [sum_inner]
    simp [real_inner_smul_left,orthonormal_iff_ite.mp hc]
  calc
    _ = inner ℝ (∑ i, inner ℝ x (C i) • C i) y := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left,real_inner_comm y]
    _ = _ := by rw [h]

def columns (C : Fin 8 → E) (Z : Fin 7 → E) : Mat 7 :=
  fun i j => inner ℝ (Z j) (C i.succ)

theorem gram (hd : Module.finrank ℝ E = 8) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (i j) :
    ((columns C Z)ᵀ * columns C Z) i j = inner ℝ (Z i) (Z j) := by
  rw [← resolution hd hc, Fin.sum_univ_succ, hz, zero_mul, zero_add]
  rfl

theorem startOrth (hd : Module.finrank ℝ E = 8) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (ho : Orthonormal ℝ Z) :
    (columns C Z)ᵀ * columns C Z = 1 := by
  ext i j
  rw [gram hd hc hz,orthonormal_iff_ite.mp ho,one_apply]

end ExitProjection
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

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 8 → E} {Z : Fin 7 → E}

def transverse (B C : Fin 8 → E) : Mat 7 := fun i j => inner ℝ (B i.succ) (C j.succ)

theorem blockOrth (hd : Module.finrank ℝ E = 8) (hb : Orthonormal ℝ B) (hc : Orthonormal ℝ C) :
    let R : Ambient 7 := fromBlocks (fun _ _ => inner ℝ (B 0) (C 0) : Mat 1)
      (fun _ j => inner ℝ (B 0) (C j.succ) : Matrix (Fin 1) (Fin 7) ℝ)
      (fun i _ => inner ℝ (B i.succ) (C 0) : Matrix (Fin 7) (Fin 1) ℝ) (transverse B C)
    R * Rᵀ = 1 := by
  intro R
  let a : Fin 1 ⊕ Fin 7 → Fin 8 := Sum.elim (fun _ => 0) Fin.succ
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) h <;> simp_all [a]
    · exact Subsingleton.elim _ _
    · exact Fin.succ_ne_zero _ h.symm
  have he (i j) : R i j = inner ℝ (B (a i)) (C (a j)) := by
    cases i <;> cases j <;> rfl
  ext i j
  rw [mul_apply, one_apply]
  simp only [transpose_apply,he]
  have hs := resolution hd hc (B (a i)) (B (a j))
  rw [Fin.sum_univ_succ,orthonormal_iff_ite.mp hb] at hs
  simp only [ha.eq_iff] at hs
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  exact hs

theorem project (hd : Module.finrank ℝ E = 8) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (i j) :
    (transverse B C * columns C Z) i j = inner ℝ (Z j) (B i.succ) := by
  rw [real_inner_comm (B i.succ), ← resolution hd hc,Fin.sum_univ_succ,hz,mul_zero,zero_add]
  rfl

end ExitProjection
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

namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B C : Fin 8 → E} {Z : Fin 7 → E}

theorem abs_det_gram {A D : Mat 7} (h : Aᵀ * A = Dᵀ * D) : |A.det| = |D.det| := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,det_transpose,← sq,← sq] at e
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with hh|hh <;> simp [hh]

theorem oriented {D₀ W : Mat 7} (hd : Module.finrank ℝ E = 8) (hc : Orthonormal ℝ C)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0)
    (hG : ∀ i j, inner ℝ (Z i) (Z j) = (D₀ᵀ * D₀) i j) (hw : Wᵀ * W = 1) :
    |(columns C Z * Wᵀ).det| = |D₀.det| := by
  have he : |(columns C Z).det| = |D₀.det| := by
    apply abs_det_gram
    ext i j
    rw [gram hd hc hz, hG]
  have hv := abs_det_gram (A:=W) (D:=1) (by simpa)
  rw [det_one,abs_one] at hv
  rw [det_mul,abs_mul,det_transpose,hv,mul_one,he]

def assemble {J W : Mat 7} {b : ℝ} (hd : Module.finrank ℝ E = 8)
    (hb : Orthonormal ℝ B) (hc : Orthonormal ℝ C) (ha : inner ℝ (B 0) (C 0) = b)
    (hz : ∀ j, inner ℝ (Z j) (C 0) = 0) (hw : Wᵀ * W = 1)
    (hj : ∀ i j : Fin 7, inner ℝ (Z j) (B i.succ) = (J * W) i j) :
    EndFrame b J (columns C Z * Wᵀ) where
  V := fun j => inner ℝ (B 0) (C j.succ)
  u := fun i => inner ℝ (B i.succ) (C 0)
  T := transverse B C
  orth := by rw [← ha]; exact blockOrth hd hb hc
  endMap := by
    have hp : transverse B C * columns C Z = J * W := by
      ext i j
      exact (project hd hc hz i j).trans (hj i j)
    rw [← Matrix.mul_assoc, hp,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hw, Matrix.mul_one]

end ExitProjection
end BoundaryArea.LC
end
end

/-! ## ExitColumns -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 正则出口的真实坐标微分、Gram 矩阵、两端速度和反向弦。 -/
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

theorem chart_speed_le (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : ℝ → X} (hx : a 0 = x) (ha : ContinuousAt a 0)
    {v : E} {w : F} (hv : HasDerivAt (P ∘ a) v 0) (hw : HasDerivAt (Q ∘ a) w 0) :
    ‖v‖ ≤ ‖w‖ := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have lim : Tendsto (fun r : ℝ => r * (r * ‖w‖)) (𝓝[>] 1) (𝓝 ‖w‖) := by
    simpa using hi.mul (hi.mul (tendsto_const_nhds (x:=‖w‖)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 1 < r := hr
  let k : ℝ≥0 := ⟨r,by linarith⟩
  obtain ⟨U,hU,hu⟩ := hp.2 k h
  obtain ⟨V,hV,hqv⟩ := hq.2 k h
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hv).norm
    ((hasDerivAt_iff_tendsto_slope.mp hw).norm.const_mul r |>.const_mul r)
  have hl : Tendsto a (𝓝[≠] 0) (𝓝 x) := hx ▸ ha.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hl.eventually (inter_mem hU hV)] with t ht
  have hi' : dist (P (a t)) (P (a 0)) ≤ r * (r * dist (Q (a t)) (Q (a 0))) :=
    (hu _ ht.1 _ (hx.symm ▸ mem_of_mem_nhds hU)).1.trans
      (mul_le_mul_of_nonneg_left (hqv _ ht.2 _ (hx.symm ▸ mem_of_mem_nhds hV)).2 k.2)
  rw [dist_eq_norm,dist_eq_norm] at hi'
  simp only [slope_def_module,norm_smul,Function.comp_apply]
  refine (mul_le_mul_of_nonneg_left hi' (norm_nonneg _)).trans_eq ?_
  ring

theorem chart_speed (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : ℝ → X} (hx : a 0 = x) (ha : ContinuousAt a 0)
    {v : E} {w : F} (hv : HasDerivAt (P ∘ a) v 0) (hw : HasDerivAt (Q ∘ a) w 0) :
    ‖v‖ = ‖w‖ := le_antisymm (chart_speed_le hp hq hx ha hv hw) (chart_speed_le hq hp hx ha hw hv)

theorem inner_of_equal_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] E} {B : V →L[ℝ] F} (h : ∀ a, ‖A a‖ = ‖B a‖) (a b) :
    inner ℝ (A a) (A b) = inner ℝ (B a) (B b) := by
  have e := congrArg (fun t : ℝ => t^2) (h (a+b))
  simp only [map_add,norm_add_sq_real,h] at e
  linarith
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

theorem radial_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a v : V) :
    HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a

theorem chart_inner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : V → X} {z : V} (hx : a z = x) (ha : ContinuousAt a z)
    {A : V →L[ℝ] E} {B : V →L[ℝ] F}
    (hv : HasFDerivAt (P ∘ a) A z) (hw : HasFDerivAt (Q ∘ a) B z) (u v) :
    inner ℝ (A u) (A v) = inner ℝ (B u) (B v) := by
  apply inner_of_equal_norm
  intro y
  have ht : z = (fun t : ℝ => z + t • y) 0 := by simp
  exact chart_speed hp hq (a:=a ∘ (fun t : ℝ => z + t • y))
    (by simpa) (ha.comp_of_eq (radial_line z y).continuousAt ht.symm)
    (hv.comp_hasDerivAt_of_eq _ (radial_line z y) ht)
    (hw.comp_hasDerivAt_of_eq _ (radial_line z y) ht)

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
namespace ExitCoordinates
open MetricVolume
variable (e : ExitCoordinates M) (u : Dir)

def S : Space 7 →L[ℝ] Space 8 :=
  fderiv ℝ (fun a => ((e.src u).symm a : Space 8)) (e.src u u)

theorem S_deriv : HasFDerivAt (fun a => ((e.src u).symm a : Space 8)) (e.S u) (e.src u u) :=
  ((e.smooth u).differentiableAt le_rfl).hasFDerivAt

theorem S_inner (a b : Space 7) :
    inner ℝ (e.S u a) (e.S u b) = inner ℝ a b := by
  let P := e.src u
  have hs : OrthogonalChart (fun y : Dir => (y:Space 8)) u := by
    refine ⟨continuous_subtype_val.continuousAt, fun k hk => ⟨univ,univ_mem,?_⟩⟩
    intro x _ y _
    have h : 1 < (k:ℝ) := hk
    have hi : dist x y ≤ k * dist x y := le_mul_of_one_le_left dist_nonneg h.le
    exact ⟨hi,hi⟩
  have he : HasFDerivAt (P ∘ P.symm) (ContinuousLinearMap.id ℝ (Space 7)) (P u) := by
    apply (hasFDerivAt_id _).congr_of_eventuallyEq
    filter_upwards [P.open_target.mem_nhds (P.map_source (e.src_mem u))] with z hz
    exact P.right_inv hz
  exact chart_inner hs (e.source_orth u) (P.left_inv (e.src_mem u))
    (P.continuousAt_symm (P.map_source (e.src_mem u))) (e.S_deriv u) he a b

theorem S_normal (a : Space 7) : inner ℝ (e.S u a) (u:Space 8) = 0 := by
  let P := e.src u
  let y := fun t : ℝ => (P.symm (P u + t • a) : Space 8)
  have hy : HasDerivAt y (e.S u a) 0 :=
    (e.S_deriv u).comp_hasDerivAt_of_eq _ (radial_line (P u) a) (by simp [P])
  have hn (t) : inner ℝ (y t) (y t) = 1 := by
    have hu : ‖y t‖ = 1 := mem_sphere_zero_iff_norm.mp (P.symm (P u + t • a)).property
    rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have he : y 0 = (u:Space 8) := by
    simp only [y,zero_smul,add_zero,P.left_inv (e.src_mem u)]
  have hh := hy.inner ℝ hy
  simp only [hn,he] at hh
  have hd := hh.unique (hasDerivAt_const 0 (1:ℝ))
  rw [real_inner_comm (e.S u a)] at hd
  linarith

end ExitCoordinates
end BoundaryArea.Eight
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

open Eight
namespace ExitProjection

def axis (i : Fin 7) : Space 7 := PiLp.basisFun 2 ℝ (Fin 7) i

theorem axis_orth : Orthonormal ℝ axis := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [axis,PiLp.inner_apply,PiLp.basisFun_apply,eq_comm]

theorem axis_gram (L : Space 7 →L[ℝ] Space 7) (i j : Fin 7) :
    let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 7))
        (PiLp.basisFun 2 ℝ (Fin 7)) L.toLinearMap
    inner ℝ (L (axis i)) (L (axis j)) = (Dᵀ * D) i j := by
  intro D
  rw [PiLp.inner_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm,RCLike.inner_apply]
  simp [D,axis,LinearMap.toMatrix_apply]

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]

namespace ExitCoordinates
open Submodule

def terminalBasis (x : (I8).boundary M) : Fin 8 → TangentSpace I8 (x:M) :=
  Fin.cons (height8.normal (x:M)) (fun i => (height8.basis x i).val)

theorem terminal_orth (x : (I8).boundary M) : Orthonormal ℝ (terminalBasis x) := by
  let b := height8.basis x
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold terminalBasis
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [real_inner_self_eq_norm_sq,height8.unit]
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero j),if_false]
    exact mem_orthogonal_singleton_iff_inner_right.mp (b j).property
  · rename_i i
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_false]
    exact mem_orthogonal_singleton_iff_inner_left.mp (b i).property
  · rename_i i j
    simp only [Fin.cons_succ,Fin.succ_inj]
    exact orthonormal_iff_ite.mp b.orthonormal i j

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance wallModelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ExitCoordinates
open MetricVolume
variable (hc : (height8.boundaryForm M).lower 1) (c : Dir)

def rawChart (x y : (I8).boundary M) := extChartAt I8 (x:M) (y:M)

variable [CompactSpace M]
include hc c in
theorem model_orth (x : (I8).boundary M) :
    ∃ L : Space 8 ≃L[ℝ] Space 8,
      OrthogonalChart (L ∘ rawChart x) x ∧
        ∀ u v, inner ℝ ((coframe I8 (x:M)).symm u) ((coframe I8 (x:M)).symm v) =
          inner ℝ (L u) (L v) := by
  let φ := extChartAt I8 (x:M)
  let A := (coframe I8 (x:M)).symm
  obtain ⟨L,_,_,hL,_,_⟩ := target_plane x c
  have hn (v : Space 8) : ‖A v‖ = ‖L.symm v‖ := by
    have hg := hL (L.symm v)
    rw [L.apply_symm_apply] at hg
    have hh := metric_center I8 (x:M) (A v) (A v)
    simp only [A,ContinuousLinearEquiv.apply_symm_apply,real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hh.symm.trans hg)
  refine ⟨L.symm,?_,?_⟩
  · refine ⟨L.symm.continuous.continuousAt.comp ((continuousAt_extChartAt (I:=I8) (x:M)).comp
      continuous_subtype_val.continuousAt),?_⟩
    intro K hK
    have hk : 1 < (K:ℝ) := by exact_mod_cast hK
    obtain ⟨U,hU,_,h⟩ := chart_between (wall_short hc) (x:M) L hL hk
    refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,?_⟩
    intro a ha b hb
    exact h _ ha _ hb
  · intro u v
    have he := congrArg (fun t : ℝ => t^2) (hn (u+v))
    simp only [map_add,norm_add_sq_real,hn] at he
    change inner ℝ (A u) (A v) = _
    linarith
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance exitMapTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

/-- 方向图中的真实出口映射。 -/
def hitMap := X₀ ∘ ((E₀).src u).symm

theorem map_deriv (h : u ∈ regularDirs D₀ p) :
    let e := E₀
    let X := hitMap hc c p u
    let a := e.src u u
    X a = X₀ u ∧ ContinuousAt X a ∧
      HasFDerivAt (e.dst (X₀ u) ∘ X) (e.linear hc c p u) a := by
  let e := E₀
  let P := e.src u
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := h
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]
    exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (A₀).toFlow v (X₀ v) := fun _ hv => e.actual_hit hc c p hv
  have hN := hR.mem_nhds hU
  have hX : ContinuousAt X₀ u :=
    ((polarAt_full hc c p).hit_continuous hc hE).continuousAt hN
  have h₀ : u ∈ interior (hitSet hc c p) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hN] with v hv
    have hh := hE v hv
    change Hits (A₀).toFlow v (endpoint hc c p v)
    rwa [← e.agrees hc c p hv]
  have hs := P.left_inv (e.src_mem u)
  have ht := P.continuousAt_symm (P.map_source (e.src_mem u))
  refine ⟨congrArg X₀ hs,hX.comp_of_eq ht hs,?_⟩
  apply ((e.expr_smooth hc c p h₀).differentiableAt le_rfl).hasFDerivAt.congr_of_eventuallyEq
  have hn : P.symm ⁻¹' R ∈ 𝓝 (P u) := ht.preimage_mem_nhds (by rwa [hs])
  filter_upwards [hn] with z hz
  change e.dst (X₀ u) (X₀ (P.symm z)) =
    e.dst (endpoint hc c p u) (endpoint hc c p (P.symm z))
  rw [show X₀ u = _ from e.agrees hc c p h,show X₀ (P.symm z) = _ from e.agrees hc c p hz]

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance exitGermTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

def Zraw := fderiv ℝ (rawChart (X₀ u) ∘ hitMap hc c p u) ((E₀).src u u)

/-- 时间函数、终点附近的极坐标延拓、真实出口导数的表达。 -/
theorem end_germ (h : u ∈ regularDirs D₀ p) :
    let x := X₀ u
    let L := 2*half (p,x)
    let z := L • (u:Space 8)
    let e := E₀
    ∃ (B : Space 8 → Space 8) (τ : Space 8 → ℝ),
      ContDiffAt ℝ 1 B z ∧
      (∀ᶠ w in 𝓝[(A₀).toFlow.D] z, extChartAt I8 (x:M) ((A₀).F w) = B w) ∧
      τ (u:Space 8) = L ∧ ContDiffAt ℝ 1 τ (u:Space 8) ∧
      (∀ᶠ v : Dir in 𝓝 u, τ (v:Space 8) = dist (p:M) (X₀ v:M) ∧
        Hits (A₀).toFlow v (X₀ v)) ∧
      HasFDerivAt (rawChart x ∘ hitMap hc c p u) (Zraw hc c p u) (e.src u u) ∧
      ∀ a : Space 7,
        let y := e.S u a
        Zraw hc c p u a =
          fderiv ℝ B z (L • y + (fderiv ℝ τ (u:Space 8) y) • (u:Space 8)) ∧
        height8.h (Zraw hc c p u a) = 0 := by
  let x := X₀ u
  let e := E₀
  let P := e.src u
  let W := fun a => (P.symm a : Space 8)
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := h
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]; exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (A₀).toFlow v (X₀ v) := fun _ hv => e.actual_hit hc c p hv
  obtain ⟨B,τ,q,hB,hb,ht,_,hd,hq,_,hdq,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hE hU
  have hs := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 8) := congrArg Subtype.val hs
  have hp : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have H := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hs] at H
  rw [nhdsWithin_eq_nhds.mpr (hR.mem_nhds hU)] at he
  have hcq : HasFDerivAt q (fderiv ℝ q (u:Space 8)) (W (P u)) := by
    rw [hw]; exact (hq.differentiableAt le_rfl).hasFDerivAt
  have hg := hcq.comp _ (e.S_deriv u)
  have hh : rawChart x ∘ hitMap hc c p u =ᶠ[𝓝 (P u)] q ∘ W := by
    filter_upwards [hp.eventually he] with a ha
    exact ha.2.2.symm
  have hz := hg.congr_of_eventuallyEq hh
  have hz' : Zraw hc c p u = (fderiv ℝ q (u:Space 8)).comp (e.S u) := hz.fderiv
  dsimp only
  rw [Shot.length_eq]
  refine ⟨B,τ,hB,hb,ht,hd,?_,hz.differentiableAt.hasFDerivAt,?_⟩
  · filter_upwards [he,hR.mem_nhds hU] with v hv hv'
    exact ⟨hv.1,hE v hv'⟩
  intro a
  rw [hz']
  exact (hdq.2 (e.S u a)).2

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance endGramTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

def Zcol (i : Fin 7) : TangentSpace I8 (X₀ u:M) :=
  (coframe I8 (X₀ u:M)).symm (Zraw hc c p u (axis i))

theorem Z_gram (h : u ∈ regularDirs D₀ p) (i j : Fin 7) :
    inner ℝ (Zcol hc c p u i) (Zcol hc c p u j) =
      ((D₀ p u)ᵀ * (D₀ p u)) i j := by
  let e := E₀
  obtain ⟨he,ht,hd⟩ := map_deriv hc c p u h
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := end_germ hc c p u h
  obtain ⟨L,hL,hl⟩ := model_orth hc c (X₀ u)
  have hg := chart_inner hL (e.target_orth (X₀ u))
      he ht (L.hasFDerivAt.comp _ hz) hd (axis i) (axis j)
  unfold Zcol
  rw [hl]
  refine hg.trans ?_
  have hu : u ∈ e.regularSet hc c p := by rw [← e.directions hc c p]; exact h
  have hm : D₀ p u = LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 7))
      (PiLp.basisFun 2 ℝ (Fin 7)) (e.linear hc c p u).toLinearMap := by
    change e.matrixAt hc c p u = _
    rw [matrixAt,if_pos hu]
  rw [hm]
  exact axis_gram _ i j

theorem Z_wall (h : u ∈ regularDirs D₀ p) (j : Fin 7) :
    inner ℝ (Zcol hc c p u j) (terminalBasis (X₀ u) 0) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hz⟩ := end_germ hc c p u h
  unfold Zcol terminalBasis
  rw [Fin.cons_zero,real_inner_comm,height8.normal_inner,ContinuousLinearEquiv.apply_symm_apply,(hz _).2,mul_zero,neg_zero]

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance volumeEndTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

def exitColumns : Mat 7 := columns (terminalBasis (X₀ u)) (Zcol hc c p u)

/-- 右乘任一起点正交换基的转置都不改变出口密度。 -/
theorem exit_det (h : u ∈ regularDirs D₀ p) {W : Mat 7} (hw : Wᵀ * W = 1) :
    |(exitColumns hc c p u * Wᵀ).det| = |(D₀ p u).det| :=
  oriented (Height.tangent_dim I8 (X₀ u:M)) (terminal_orth _) (Z_wall hc c p u h)
    (Z_gram hc c p u h) hw

theorem exitColumns_gram (h : u ∈ regularDirs D₀ p) :
    (exitColumns hc c p u)ᵀ * exitColumns hc c p u = (D₀ p u)ᵀ * (D₀ p u) := by
  ext i j
  exact (gram (Height.tangent_dim I8 (X₀ u:M)) (terminal_orth _)
    (Z_wall hc c p u h) i j).trans (Z_gram hc c p u h i j)
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]

namespace ExitCoordinates
variable {x y : M}

/-- 仅按端点相等改写纤维的基点，不涉及沿曲线平移。 -/
def atPoint (h : x = y) (v : TangentSpace I8 x) : TangentSpace I8 y :=
  h ▸ v

omit [IsManifold I8 3 M] in
theorem atPoint_inner (h : x = y) (v w : TangentSpace I8 x) :
    inner ℝ (atPoint h v) (atPoint h w) = inner ℝ v w := by
  subst y
  rfl

omit [IsManifold I8 3 M] in
theorem atPoint_orth (h : x = y) {b : Fin 8 → TangentSpace I8 x}
    (ho : Orthonormal ℝ b) : Orthonormal ℝ (fun i => atPoint h (b i)) := by
  subst y
  exact ho

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem atPoint_velocity {γ : ℝ → M} {S : Set ℝ} {t : ℝ} (h : γ t = y) :
    coframe I8 y (atPoint h (curveVelocity I8 γ S t)) =
      derivWithin (extChartAt I8 y ∘ γ) S t := by
  subst y
  exact (coframe I8 (γ t)).apply_symm_apply _

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p x : (I8).boundary M} {c θ : Dir} {A : Polar (Space 8) p}
namespace ExitCoordinates

omit [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
theorem initial_chart {B : Space 8 → Space 8} {L : Space 8 ≃L[ℝ] Space 8}
    (hs : Seed I8 A.toFlow B) (hd : HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0)
    {l : ℝ} (hl : 0 < l) (hz : l • (θ:Space 8) ∈ A.toFlow.D) :
    HasDerivWithinAt (fun t : ℝ => extChartAt I8 (p:M) (A.F (t • (θ:Space 8))))
      (L θ) (Icc 0 l) 0 := by
  let f := fun t : ℝ => t • (θ:Space 8)
  have hv : HasDerivAt f (θ:Space 8) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (θ:Space 8)
  have hf : MapsTo f (Icc 0 l) A.toFlow.D := by
    intro t ht
    have hh := A.toFlow.star_D hz (show t/l ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh
  have h₀ : f 0 = 0 := zero_smul ℝ _
  have ht : Tendsto f (𝓝[Icc 0 l] 0) (𝓝[A.toFlow.D] 0) := by
    rw [← h₀]
    exact hv.continuousAt.continuousWithinAt.tendsto_nhdsWithin hf
  have he : (fun t : ℝ => extChartAt I8 (p:M) (A.F (t • (θ:Space 8)))) =ᶠ[𝓝[Icc 0 l] 0] B ∘ f :=
    (ht.eventually hs.2).mono fun _ h => h.2.1
  exact (hd.comp_hasDerivAt_of_eq 0 hv h₀.symm).hasDerivWithinAt.congr_of_eventuallyEq
    he (he.eq_of_nhdsWithin (left_mem_Icc.mpr hl.le))

end ExitCoordinates
end BoundaryArea.Eight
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem backwards_derivative {f g : ℝ → E} {v : E} (hl : 0 < L)
    (h : HasDerivWithinAt f v (Icc 0 L) 0) (he : ∀ t ∈ Icc 0 L, g t = f (L-t)) :
    derivWithin g (Icc 0 L) L = -v := by
  let b := fun t : ℝ => L-t
  have hb : HasDerivAt b (-1) L := (hasDerivAt_id' L).const_sub L
  have hm : MapsTo b (Icc 0 L) (Icc 0 L) :=
    fun t ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hf : HasDerivWithinAt f v (Icc 0 L) (b L) := by simpa only [b,sub_self] using h
  have hd : HasDerivWithinAt (f ∘ b) (-v) (Icc 0 L) L := by
    simpa only [neg_one_smul] using hf.scomp L hb.hasDerivWithinAt hm
  have ht := right_mem_Icc.mpr hl.le
  exact (hd.congr_of_mem he ht).derivWithin (uniqueDiffOn_Icc hl L ht)
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance reverseRealTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

theorem incoming_hits {x : (I8).boundary M} (hne : x ≠ p) :
    Hits (A₀).toFlow (incoming hc c D₀ p x) x := by
  unfold incoming
  split
  · rename_i h
    have he : X₀ h.choose = x := h.choose_spec.2
    have ht : Hits (A₀).toFlow h.choose (X₀ h.choose) :=
      (naturalCoordinates hc c).actual_hit hc c p h.choose_spec.1
    rw [he] at ht
    exact ht
  change Hits (A₀).toFlow (arrival_exists hc c p x hne).choose x
  have hh := (arrival_exists hc c p x hne).choose_spec.2
  unfold exitPoint at hh
  split at hh
  · rename_i h
    have ht := h.choose_spec
    rw [hh] at ht
    exact ht
  exact (hne hh.symm).elim

theorem reversed_path (h : u ∈ regularDirs D₀ p) :
    let x := X₀ u
    let l := 2 * half (p,x)
    let v := incoming hc c D₀ x p
    let Q := polarAt hc c x
    Hits Q.toFlow v p ∧
      ∀ t ∈ Icc 0 l, (A₀).F (t • (u:Space 8)) = Q.F ((l-t) • (v:Space 8)) := by
  let x := X₀ u
  let l := dist (p:M) (x:M)
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  have hu : Hits (A₀).toFlow u x := (E₀).actual_hit hc c p h
  have hne : p ≠ x := fun he => (dist_pos.mp hu.1) (congrArg Subtype.val he)
  have hv : Hits Q.toFlow v p := incoming_hits hc c x hne
  have he : dist (x:M) (p:M) = l := dist_comm _ _
  have hseg := hv.unit
  rw [he] at hseg
  let β := fun s : ℝ => Q.F ((l-s) • (v:Space 8))
  have hb : UnitSegment β l := hseg.backwards le_rfl le_rfl
  have h₀ : β 0 = (p:M) := by
    have hm := hv.2.2
    rw [he] at hm
    simpa only [β,sub_zero] using hm
  have h₁ : β l = (x:M) := by simp only [β,sub_self,zero_smul,Q.origin]
  obtain ⟨_,_,_,k,_⟩ := (polarAt_full hc c p).localDisk
  obtain ⟨w,_,hw,hw'⟩ := k.realizes hu.1 β hb h₀
  have hh : Hits (A₀).toFlow w x := ⟨hu.1,by rw [k.shortest]; exact hw,
    (hw' l (right_mem_Icc.mpr hu.1.le)).trans h₁⟩
  have hs := (first_direction_spec hc c p (x:=x) ⟨u,h,rfl⟩).2
  have heq : w = u := ((hs w).mp hh).trans ((hs u).mp hu).symm
  subst w
  dsimp only
  rw [Shot.length_eq]
  exact ⟨hv,hw'⟩
end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## RayProjection -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 反向弦的法向符号、起点换基、开弦变分公式的单侧极限及局部相空间 Jacobi 方程。 -/
noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance lastFrameTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

include h in
theorem at_exit : (fun s : ℝ => (A₀).F (s • (u:Space 8))) ℓ₀ = (X₀ u:M) := by
  rw [Shot.length_eq]
  exact ((E₀).actual_hit hc c p h).2.2

def finalAxes (i : Fin 8) : TangentSpace I8 (X₀ u:M) :=
  atPoint (at_exit hc c p u h) ((J₀).vec i ℓ₀)

theorem final_orth : Orthonormal ℝ (finalAxes hc c p u h) :=
  atPoint_orth (b:=fun i => (J₀).vec i ℓ₀) (at_exit hc c p u h)
    ((J₀).ortho _ (right_mem_Icc.mpr (J₀).length.le))

theorem at_origin : (fun s : ℝ => (A₀).F (s • (u:Space 8))) 0 = (p:M) := by simp only [zero_smul,(A₀).origin]

def firstAxes (i : Fin 8) : TangentSpace I8 (p:M) :=
  atPoint (at_origin hc c p u) ((J₀).vec i 0)

theorem first_orth : Orthonormal ℝ (firstAxes hc c p u h) :=
  atPoint_orth (b:=fun i => (J₀).vec i 0) (at_origin hc c p u)
    ((J₀).ortho _ (left_mem_Icc.mpr (J₀).length.le))

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance originRotTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

/-- 极坐标在零点的导数。 -/
def startVector (L : Space 8 ≃L[ℝ] Space 8) (a : Space 8) : TangentSpace I8 (p:M) :=
  (coframe I8 (p:M)).symm (L a)

def startColumns (L : Space 8 ≃L[ℝ] Space 8) (i : Fin 7) :=
  startVector p L ((E₀).S u (axis i))

def rotation (L : Space 8 ≃L[ℝ] Space 8) :=
  columns (firstAxes hc c p u h) (startColumns hc c p u L)

theorem rotation_orth {B : Space 8 → Space 8} {L : Space 8 ≃L[ℝ] Space 8}
    (hs : Seed I8 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0)
    (hi : ∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    (rotation hc c p u h L)ᵀ * rotation hc c p u h L = 1 := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I8 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I8 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  apply startOrth (Height.tangent_dim I8 (p:M)) (first_orth hc c p u h)
  · intro j
    unfold startColumns
    rw [hr,hv,(E₀).S_normal]
  · apply orthonormal_iff_ite.mpr
    intro i j
    unfold startColumns
    rw [hv,(E₀).S_inner,orthonormal_iff_ite.mp axis_orth]
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance reverseCosTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

theorem final_cosine (origin : WithOrigin c (polarAt hc c (X₀ u))) :
    inner ℝ (finalAxes hc c p u h 0) (terminalBasis (X₀ u) 0) = b₀ (p,X₀ u) := by
  let x := X₀ u
  let l := ℓ₀
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  obtain ⟨B,L,hs,hd,_,ha⟩ := origin
  obtain ⟨hv,he⟩ := reversed_path hc c p u h
  have hl : 0 < l := (J₀).length
  have hz : l • (v:Space 8) ∈ Q.toFlow.D := by
    have hh := hv.2.1
    rw [show dist (x:M) (p:M) = l by unfold l; rw [Shot.length_eq]; exact dist_comm _ _] at hh
    exact hh
  have h₁ := initial_chart (A:=Q) (θ:=v) hs hd hl hz
  have hm : derivWithin (extChartAt I8 (x:M) ∘ (fun s : ℝ => (A₀).F (s • (u:Space 8)))) (Icc 0 l) l = - L v := by
    apply backwards_derivative hl h₁
    intro t ht
    exact congrArg (extChartAt I8 (x:M)) (he t ht)
  change inner ℝ (atPoint (at_exit hc c p u h) ((J₀).vec 0 l)) (height8.normal (x:M)) =
    inner ℝ (v:Space 8) (c:Space 8)
  rw [real_inner_comm (height8.normal _),height8.normal_inner,(J₀).tangent,
    (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=l) (S:=Icc 0 ℓ₀) (at_exit hc c p u h)).trans hm,map_neg,mul_neg,neg_neg,ha]
end ExitCoordinates
end BoundaryArea.Eight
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

theorem last_radial {D : Set E} {B G : E → F} {u : E} (hl : 0 < L)
    (hD : ∀ s ∈ Icc 0 L, s • u ∈ D)
    (hc : ContDiffAt ℝ 1 B (L • u)) (he : G =ᶠ[𝓝[D] (L • u)] B) :
    derivWithin (fun t : ℝ => G (t • u)) (Icc 0 L) L = fderiv ℝ B (L • u) u := by
  have hv : HasDerivAt (fun t : ℝ => t • u) u L := by
    simpa only [one_smul] using (hasDerivAt_id' L).smul_const u
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[Icc 0 L] L) (𝓝[D] (L • u)) :=
    hv.continuousAt.continuousWithinAt.tendsto_nhdsWithin hD
  have hf : (fun t : ℝ => G (t • u)) =ᶠ[𝓝[Icc 0 L] L] B ∘ (fun t : ℝ => t • u) :=
    ht.eventually he
  have hm := right_mem_Icc.mpr hl.le
  exact (((hc.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ hv).hasDerivWithinAt.congr_of_eventuallyEq
    hf (hf.eq_of_nhdsWithin hm)).derivWithin (uniqueDiffOn_Icc hl L hm)

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]

namespace ExitCoordinates
variable {x y : M}

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem atPoint_components {γ : ℝ → M} {t : ℝ} (h : γ t = y)
    (V : ∀ s, TangentSpace I8 (γ s)) :
    coframe I8 y (atPoint h (V t)) = alongChart I8 γ y V t := by
  subst y
  apply (coframe I8 (γ t)).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have ht := in_triv (mem_extChartAt_source (I:=I8) (γ t))
  exact ((trivAt I8 (γ t)).symmL_continuousLinearMapAt (R:=ℝ) ht (V t)).symm

end ExitCoordinates
end BoundaryArea.Eight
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

theorem constant_on_segment {f : ℝ → ℝ} (hl : 0 < L) (hc : Continuous f)
    (hf : ∀ t ∈ Ioo 0 L, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    f t = f 0 := by
  have hm : (0:ℝ) ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne]; exact left_mem_Icc.mpr hl.le
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds (x:=f t)) (hc.continuousWithinAt (x:=0) (s:=Ioo 0 L)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hf r hr).deriv) ht hs

theorem jacobi_of_zero (v : Variation m L) (hl : 0 < L)
    (hk : ∀ t ∈ Ioo 0 L, v.K t = 0) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    v.J s = s • (1 : Mat m) := by
  ext i j
  have hv (t) (ht : t ∈ Ioo 0 L) : v.V t i j = (1 : Mat m) i j := by
    have he := constant_on_segment (f:=fun r => v.V r i j) hl
      (continuous_iff_continuousAt.mpr fun r => (v.dV r i j).continuousAt)
      (fun r hr => by
        have h := v.dV r i j
        rw [v.ode r (Ioo_subset_Icc_self hr),hk r hr,Matrix.zero_mul,neg_zero] at h
        exact h) ht
    dsimp only at he
    rwa [v.speed] at he
  have he := constant_on_segment (f:=fun r => v.J r i j - r * (1 : Mat m) i j) hl
    ((continuous_iff_continuousAt.mpr fun r => (v.dJ r i j).continuousAt).sub
      (continuous_id.mul continuous_const))
    (fun r hr => by
      have h := (v.dJ r i j).sub ((hasDerivAt_id' r).mul_const ((1 : Mat m) i j))
      rw [one_mul,hv r hr,sub_self] at h
      exact h) hs
  dsimp only at he
  rw [v.zero,zero_mul,sub_zero,Matrix.zero_apply,sub_eq_zero] at he
  exact he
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

/-- 只在最短向量域内相等的局部延拓，在端点只沿开弦取极限。 -/
theorem radial_limit {D : Set E} {B G : E → F} {u a : E} {Y : ℝ → F}
    (hl : 0 < L)
    (hc : ContDiffAt ℝ 1 B (L • u)) (he : G =ᶠ[𝓝[D] (L • u)] B)
    (hy : ContinuousWithinAt Y (Icc 0 L) L)
    (hi : ∀ᶠ s in 𝓝[Ioo 0 L] L, DifferentiableAt ℝ B (s • u) →
      G =ᶠ[𝓝[D] (s • u)] B → fderiv ℝ B (s • u) (s • a) = Y s) :
    fderiv ℝ B (L • u) (L • a) = Y L := by
  have hm : L ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne]; exact right_mem_Icc.mpr hl.le
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  have ht : ContinuousAt (fun s : ℝ => s • u) L := continuousAt_id.smul continuousAt_const
  have hb : ContinuousAt (fderiv ℝ B) ((fun s : ℝ => s • u) L) := (hc.fderiv_right (by norm_num : (0:WithTop ℕ∞)+1 ≤ 1)).continuousAt
  have hv : ContinuousAt (fun s => fderiv ℝ B (s • u) (s • a)) L :=
    (hb.comp (f:=fun s : ℝ => s • u) ht).clm_apply (continuousAt_id.smul continuousAt_const)
  refine tendsto_nhds_unique_of_eventuallyEq (hv.continuousWithinAt (s:=Ioo 0 L))
    (hy.mono Ioo_subset_Icc_self) ?_
  have hg := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (ht.eventually hg),
    mem_nhdsWithin_of_mem_nhds (ht.eventually (hc.eventually (by norm_num)))] with s hs hs' hd
  exact hs (hd.differentiableAt le_rfl) (eventually_nhdsWithin_iff.mpr hs')
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance projectionEndTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

def initialCoord (a : Space 8) : Coeff 7 :=
  fun i => inner ℝ (startVector p L a) (firstAxes hc c p u h i.succ)

/-- 变分恒等式的右端，只用实际平行场及 Jacobi 初值解。 -/
def expected (q : M) (a : Space 8) (s : ℝ) : Space 8 :=
  (s * inner ℝ a (u:Space 8)) • alongChart I8 (fun s : ℝ => (A₀).F (s • (u:Space 8))) q ((J₀).vec 0) s +
    alongChart I8 (fun s : ℝ => (A₀).F (s • (u:Space 8))) q ((J₀).field (initialCoord hc c p u h L a)) s

/-- 仅在开弦上的微分识别，量词中的局部代表只须在最短域上相等。 -/
def RayLaw : Prop :=
  ∀ s ∈ Ioo 0 ℓ₀, ∀ q : M, (fun s : ℝ => (A₀).F (s • (u:Space 8))) s ∈ (extChartAt I8 q).source →
    ∀ B : Space 8 → Space 8, DifferentiableAt ℝ B (s • (u:Space 8)) →
      (extChartAt I8 q ∘ (A₀).F) =ᶠ[𝓝[(A₀).toFlow.D] (s • (u:Space 8))] B →
      ∀ a, fderiv ℝ B (s • (u:Space 8)) (s • a) = expected hc c p u h L q a s

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance basisAtZeroTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

theorem coord_product {B : Space 8 → Space 8}
    (hs : Seed I8 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0)
    (hi : ∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (a b : Space 8) :
    inner ℝ a (u:Space 8) * inner ℝ b (u:Space 8) +
       initialCoord hc c p u h L a ⬝ᵥ initialCoord hc c p u h L b = inner ℝ a b := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I8 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I8 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  have he := resolution (Height.tangent_dim I8 (p:M)) (first_orth hc c p u h)
    (startVector p L a) (startVector p L b)
  rw [Fin.sum_univ_succ,hr,hv,hv,hv] at he
  exact he
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance fieldInnerTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

theorem model_inner {s : ℝ} (ht : s ∈ Icc 0 ℓ₀) (a b : Space 8) :
    let y := (fun s : ℝ => (A₀).F (s • (u:Space 8))) s
    metricIn I8 y (extChartAt I8 y y)
      (expected hc c p u h L y a s) (expected hc c p u h L y b s) =
    s^2 * (inner ℝ a (u:Space 8) * inner ℝ b (u:Space 8)) +
      ((J₀).v.J s *ᵥ initialCoord hc c p u h L a) ⬝ᵥ
      ((J₀).v.J s *ᵥ initialCoord hc c p u h L b) := by
  let d := J₀
  let y := (fun s : ℝ => (A₀).F (s • (u:Space 8))) s
  let V := fun a => d.field (initialCoord hc c p u h L a) s
  let W := fun a => (s * inner ℝ a (u:Space 8)) • d.vec 0 s + V a
  have he (a) : expected hc c p u h L y a s = coframe I8 y (W a) := by
    unfold W expected V
    rw [map_add,map_smul]
    have hev (X : ∀ r, TangentSpace I8 ((fun s : ℝ => (A₀).F (s • (u:Space 8))) r)) :
        coframe I8 y (X s) = alongChart I8 (fun s : ℝ => (A₀).F (s • (u:Space 8))) y X s :=
      atPoint_components (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=s) (y:=y) rfl X
    exact congrArg₂ (· + ·)
      (congrArg (fun z : Space 8 => (s * inner ℝ a (u:Space 8)) • z) (hev (d.vec 0)).symm)
      (hev (d.field (initialCoord hc c p u h L a))).symm
  have hv (a) : inner ℝ (V a) (d.vec 0 s) = 0 := d.normal ht _
  have hv' (a) : inner ℝ (d.vec 0 s) (V a) = 0 := (real_inner_comm _ _).trans (hv a)
  have hh : inner ℝ (d.vec 0 s) (d.vec 0 s) = 1 := by
    simpa using orthonormal_iff_ite.mp (d.ortho s ht) 0 0
  intro yy
  rw [he,he,metric_center]
  unfold W
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,hh,hv,hv']
  have hp : inner ℝ (V a) (V b) =
      (d.v.J s *ᵥ initialCoord hc c p u h L a) ⬝ᵥ (d.v.J s *ᵥ initialCoord hc c p u h L b) :=
    d.pairing ht _ _
  rw [hp]
  ring
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance limitLinkTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

theorem law_limit (hw : RayLaw hc c p u h L)
    {B : Space 8 → Space 8}
    (hcB : ContDiffAt ℝ 1 B (ℓ₀ • (u:Space 8)))
    (he : ∀ᶠ w in 𝓝[(A₀).toFlow.D] (ℓ₀ • (u:Space 8)),
      extChartAt I8 (X₀ u:M) ((A₀).F w) = B w) (a : Space 8) :
    fderiv ℝ B (ℓ₀ • (u:Space 8)) (ℓ₀ • a) = expected hc c p u h L (X₀ u:M) a ℓ₀ := by
  let d := J₀
  let q := (X₀ u:M)
  have ht := right_mem_Icc.mpr d.length.le
  have hp : (fun s : ℝ => (A₀).F (s • (u:Space 8))) ℓ₀ ∈ (extChartAt I8 q).source := by
    change (A₀).F (ℓ₀ • (u:Space 8)) ∈ _
    have ha : (A₀).F (ℓ₀ • (u:Space 8)) = q := at_exit hc c p u h
    rw [ha]
    exact mem_extChartAt_source _
  apply radial_limit (Y:=expected hc c p u h L q a) (G:=extChartAt I8 q ∘ (A₀).F) (D:=(A₀).toFlow.D) d.length hcB he
  · have hm : ContinuousWithinAt (fun s : ℝ => s * inner ℝ a (u:Space 8)) (Icc 0 ℓ₀) ℓ₀ :=
      continuousWithinAt_id.mul continuousWithinAt_const
    exact ((hm.smul
      (d.parallel 0 _ ht q hp).continuousWithinAt).add
        (((d.equation ht (initialCoord hc c p u h L a)).1 q hp).continuousWithinAt))
  · have hs := (d.unit.cont _ ht).mono (show Ioo 0 ℓ₀ ⊆ Icc 0 ℓ₀ from Ioo_subset_Icc_self)
    filter_upwards [self_mem_nhdsWithin,hs.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds' hp)] with s hs' hq
    exact fun hb he' => hw s hs' q hq B hb he' a
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : P} {g : E → Form E} {c W : P → E}

/-- 在喷流的相空间里，位置和速度分别二阶光滑已足够。 -/
theorem jacobi_phase (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z) (i j : P)
    (hv : ContDiffAt ℝ 2 W z) (heq : partialD j c =ᶠ[𝓝 z] W)
    (hgeo : ∀ᶠ y in 𝓝 z, nabla g c j W y = 0) :
    nabla g c j (nabla g c j (partialD i c)) z +
      curvatureForm (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (W z) (W z) = 0 := by
  have he : nabla g c i W =ᶠ[𝓝 z] nabla g c j (partialD i c) := by
    filter_upwards [hc.continuousAt.eventually h.eventually,hc.eventually (by simp),
      eventually_eventually_nhds.mpr heq] with y hy ky ey
    have hy' : partialD j c =ᶠ[𝓝 y] W := ey
    exact (nabla_local hy'.symm g c i).trans (exchange hy ky i j)
  have hz : nabla g c i (fun _ => 0) z = 0 := by simp [nabla,partialD]
  have hk := nabla_commute h hc hv i j
  rw [nabla_local he g c j,nabla_local (V:=fun _ => 0) hgeo g c i,hz,heq.eq_of_nhds] at hk
  rw [← hk]
  abel

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}

theorem time_phase {w : (E × E) × ℝ} {f : (E × E) × ℝ → E} {u : E}
    (hf : ContDiffAt ℝ 2 f w)
    (hu : HasDerivAt (fun t => f (w.1,t)) u w.2) :
    partialD ((0:E × E),(1:ℝ)) f w = u := by
  have h : HasDerivAt (fun t : ℝ => (w.1,t)) ((0:E × E),(1:ℝ)) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' w.2)
  exact ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ h rfl).unique hu

variable [FiniteDimensional ℝ E]

/-- 在 C³ 度量下，局部测地线流对任意初始相向量的导数均满足 Jacobi 方程。 -/
theorem flow_jacobi (hg : MetricAt g x) (hd : ContDiffAt ℝ 3 g x) (v : E) :
    ∃ Φ : (E × E) × ℝ → E × E, ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),
      ContDiffAt ℝ 2 Φ w ∧ Runs g Φ w ∧
      let c := fun y => (Φ y).1
      let j := ((0:E × E),(1:ℝ))
      ∀ a : E × E, nabla g c j (nabla g c j (partialD (a,(0:ℝ)) c)) w +
        curvatureForm (gamma g (c w)) (fderiv ℝ (gamma g) (c w))
          (partialD (a,(0:ℝ)) c w) (Φ w).2 (Φ w).2 = 0 := by
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) hg.pos (by norm_num; exact hd) v
  let c := fun y => (Φ y).1
  let V := fun y => (Φ y).2
  let j := ((0:E × E),(1:ℝ))
  have he : c ((x,v),0) = x := congrArg Prod.fst hΦ.self_of_nhds.2.1
  have ht : Tendsto c (𝓝 ((x,v),(0:ℝ))) (𝓝 x) := by
    have h : ContinuousAt c ((x,v),0) := hΦ.self_of_nhds.1.fst.continuousAt
    simpa only [he] using h.tendsto
  have ha : ∀ᶠ y in 𝓝 ((x,v),(0:ℝ)), partialD j c y = V y ∧ nabla g c j V y = 0 := by
    filter_upwards [hΦ] with y hy
    have h₁ : partialD j c y = V y := time_phase hy.1.fst hy.2.2.1
    have h₂ : partialD j V y = -gamma g (c y) (V y) (V y) := time_phase hy.1.snd hy.2.2.2
    exact ⟨h₁,by rw [nabla,h₂,h₁,neg_add_cancel]⟩
  refine ⟨Φ,?_⟩
  filter_upwards [hΦ,ht.eventually hg.eventually,eventually_eventually_nhds.mpr ha] with w hw hm hs
  have hh : ∀ᶠ y in 𝓝 w, partialD j c y = V y ∧ nabla g c j V y = 0 := hs
  exact ⟨hw.1,hw.2, fun a => jacobi_phase (c:=c) (W:=V) hm hw.1.fst (a,0) j hw.1.snd
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)⟩
end BoundaryArea.LC
end
end

/-! ## BeamArea -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 真实出口的投影和体积因子，从开弦上的变分公式导出终点矩阵及平坦拉回，再接入八维面积比较。 -/
noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance jacobiColumnsTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

/-- 出口第 j 列分解为固定时间 Jacobi 场与变出口时间产生的速度项。 -/
theorem exit_column (hw : RayLaw hc c p u h L) (j : Fin 7) :
    ∃ r : ℝ, Zcol hc c p u j =
      atPoint (at_exit hc c p u h)
        ((J₀).field (initialCoord hc c p u h L ((E₀).S u (axis j))) ℓ₀) +
        r • finalAxes hc c p u h 0 := by
  let d := J₀
  let q := (X₀ u:M)
  let a := (E₀).S u (axis j)
  obtain ⟨B,τ,hb,he,_,_,_,_,hz⟩ := end_germ hc c p u h
  have hD : ∀ t ∈ Icc 0 ℓ₀, t • (u:Space 8) ∈ (A₀).toFlow.D := by
    have h₀ : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
      rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
    intro t ht
    have hh := (A₀).toFlow.star_D h₀ (show t/ℓ₀ ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg ht.1 d.length.le,(div_le_one d.length).mpr ht.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ d.length.ne'] at hh
  have hr : coframe I8 q (finalAxes hc c p u h 0) = fderiv ℝ B (ℓ₀ • (u:Space 8)) (u:Space 8) := by
    unfold finalAxes
    rw [(J₀).tangent,atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=ℓ₀) (S:=Icc 0 ℓ₀) (at_exit hc c p u h)]
    exact last_radial (G:=extChartAt I8 q ∘ (A₀).F) d.length hD hb he
  have hJ := law_limit hc c p u h L hw hb he a
  have hno : inner ℝ a (u:Space 8) = 0 := (E₀).S_normal u _
  rw [expected,hno,mul_zero,zero_smul,zero_add] at hJ
  refine ⟨fderiv ℝ τ (u:Space 8) a,?_⟩
  let r := fderiv ℝ τ (u:Space 8) a
  let H := fderiv ℝ B (ℓ₀ • (u:Space 8))
  have hz' : coframe I8 q (Zcol hc c p u j) = H (ℓ₀ • a + r • (u:Space 8)) :=
    ((coframe I8 q).apply_symm_apply (Zraw hc c p u (axis j))).trans (hz (axis j)).1
  apply (coframe I8 q).injective
  rw [hz', map_add H, map_smul H r, map_add (coframe I8 q), map_smul (coframe I8 q),hr]
  apply congrArg (fun y => y + r • H (u:Space 8))
  exact hJ.trans (atPoint_components (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=ℓ₀) (at_exit hc c p u h)
    (d.field (initialCoord hc c p u h L a))).symm

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance columnRealTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

theorem column_inner (hw : RayLaw hc c p u h L) (i j : Fin 7) :
    inner ℝ (Zcol hc c p u j) (finalAxes hc c p u h i.succ) =
      ((J₀).v.J ℓ₀ * rotation hc c p u h L) i j := by
  obtain ⟨r,hr⟩ := exit_column hc c p u h L hw j
  rw [hr,inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp (final_orth hc c p u h),
    if_neg (Fin.succ_ne_zero i).symm,mul_zero,add_zero]
  unfold finalAxes
  rw [atPoint_inner]
  exact (J₀).coord (right_mem_Icc.mpr (J₀).length.le)
    ((J₀).v.J ℓ₀ *ᵥ initialCoord hc c p u h L ((E₀).S u (axis j))) i

end ExitCoordinates
end BoundaryArea.Eight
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

open Eight

theorem interior_radius {D : Set (Space 8)} {u : Dir} {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ v : Dir in 𝓝 u, ∀ r ∈ Icc 0 L, r • (v:Space 8) ∈ D) (hl : s < L) :
    D ∈ 𝓝 (s • (u:Space 8)) := by
  rw [nhds_subtype _ u] at h
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp h
  let z := s • (u:Space 8)
  have hz : ‖z‖ = s := by
    unfold z
    rw [norm_smul,Angle.unit,Real.norm_eq_abs,abs_of_pos hs,mul_one]
  have hp : 0 < ‖z‖ := hz.symm ▸ hs
  have hc : ContinuousAt (fun w : Space 8 => ‖w‖⁻¹ • w) z :=
    (continuousAt_id.norm.inv₀ hp.ne').smul continuousAt_id
  have he : ‖z‖⁻¹ • z = (u:Space 8) := by
    rw [hz]
    exact inv_smul_smul₀ hs.ne' _
  have hv : ∀ᶠ w in 𝓝 z, ‖w‖⁻¹ • w ∈ V := hc.preimage_mem_nhds (by rwa [he])
  have hn : ∀ᶠ w in 𝓝 z, ‖w‖ ∈ Ioo 0 L :=
    continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hp (by rwa [hz]))
  filter_upwards [hv,hn] with w hw ht
  let v : Dir := ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),inv_mul_cancel₀ ht.1.ne'])⟩
  have hm : ∀ r ∈ Icc 0 L, r • (v:Space 8) ∈ D := @hsub v hw
  have hh : ‖w‖ • ‖w‖⁻¹ • w ∈ D := hm _ (Ioo_subset_Icc_self ht)
  rwa [smul_inv_smul₀ ht.1.ne'] at hh

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance flatFromJacTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)

theorem open_pull (hw : RayLaw hc c p u h L) {B : Space 8 → Space 8}
    (hs : Seed I8 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0)
    (hi : ∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    OpenJacobi (A₀) u (J₀).v (initialCoord hc c p u h L) := by
  intro s ht a b
  let z := s • (u:Space 8)
  let y := (A₀).F z
  let H := extChartAt I8 y ∘ (A₀).F
  have hz : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  obtain ⟨hm,hy⟩ := beam_inside (A:=A₀) (θ:=u) (wall_short hc) (J₀).length hz ht
  have hh : DifferentiableAt ℝ H z := ((polarAt_full hc c p).center hm hy).1.hasFDerivAt.differentiableAt
  have hh' := hw s ht y (mem_extChartAt_source _) H hh Filter.EventuallyEq.rfl
  have hp := model_inner hc c p u h L (Ioo_subset_Icc_self ht) a b
  dsimp only at hp
  rw [← hh' a,← hh' b] at hp
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at hp
  have ha := coord_product hc c p u h L hs hd hi a b
  change s * (s * centerPull I8 (A₀).F z a b) = _ at hp
  rw [← ha]
  change s^2 * (centerPull I8 (A₀).F z a b - _ + _) = _
  linarith only [hp]
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance openShortestTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

include h in
theorem domain_open {s : ℝ} (ht : s ∈ Ioo 0 ℓ₀) :
    (A₀).toFlow.D ∈ 𝓝 (s • (u:Space 8)) := by
  obtain ⟨B,τ,_,_,hτ,hd,he,_⟩ := end_germ hc c p u h
  obtain ⟨r,hs,hr⟩ := exists_between ht.2
  have hc' : ContinuousAt (fun v : Dir => τ (v:Space 8)) u :=
    hd.continuousAt.comp continuous_subtype_val.continuousAt
  have h₁ : ∀ᶠ v : Dir in 𝓝 u, r < τ (v:Space 8) :=
    hc'.preimage_mem_nhds (Ioi_mem_nhds (by rwa [hτ]))
  apply interior_radius ht.1 _ hs
  filter_upwards [he,h₁] with v hv hv'
  rw [hv.1] at hv'
  intro y hy
  let d := dist (p:M) (X₀ v:M)
  have hm := (A₀).toFlow.star_D hv.2.2.1 (show y/d ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hy.1 hv.2.1.le,(div_le_one hv.2.1).mpr (hy.2.trans hv'.le)⟩)
  change (y/d) • d • (v:Space 8) ∈ (A₀).toFlow.D at hm
  rwa [smul_smul,div_mul_cancel₀ _ hv.2.1.ne'] at hm
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance rayLawTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (o : WithOrigin c (polarAt hc c p))

/-- 对实际极坐标的初值导数验证开弦变分公式。 -/
def InteriorLaw : Prop :=
  ∀ (B : Space 8 → Space 8) (L : Space 8 ≃L[ℝ] Space 8),
    Seed I8 (A₀).toFlow B → HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0 →
    (∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) →
    RayLaw hc c p u h L

def sourceMatrix : Mat 7 :=
  rotation hc c p u h (Classical.choose (Classical.choose_spec o))

theorem sourceMatrix_orth : (sourceMatrix hc c p u h o)ᵀ * sourceMatrix hc c p u h o = 1 := by
  let ho := Classical.choose_spec (Classical.choose_spec o)
  exact rotation_orth hc c p u h ho.1 ho.2.1 ho.2.2.1

def projectedD : Mat 7 := exitColumns hc c p u * (sourceMatrix hc c p u h o)ᵀ

theorem projected_volume :
    |(projectedD hc c p u h o).det| = |(D₀ p u).det| :=
  exit_det hc c p u h (sourceMatrix_orth hc c p u h o)

/-- 反向定义的余弦等于分块的左上角。 -/
theorem terminal_angle (ox : WithOrigin c (polarAt hc c (X₀ u))) :
    inner ℝ (finalAxes hc c p u h 0) (terminalBasis (X₀ u) 0) = b₀ (p,X₀ u) :=
  final_cosine hc c p u h ox

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance differentialStageTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

/-- 本地相空间导数以真实射线为自变量，速度分量也包含在内。 -/
theorem Seed.phase_smooth {B : E → E} (h : Seed I F B)
    (hs : ShortCharts (I.interior M)) (hz : z ∈ F.D) (hn : z ≠ 0)
    (ht : t ∈ Ioo (0:ℝ) 1) (hta : t < a) (ha : F.D ∈ 𝓝 (a • z))
    (hq : beam F z t ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 1 (fun w => recordAt I q (beam F w) t) z := by
  have hb := beam_arc (F:=F) hs (ht.1.trans hta) hta ht.1 (mem_of_mem_nhds ha) hn
  obtain ⟨p,hp⟩ := h.launch hs hz hn t ht
  obtain ⟨P,hP,_,_,hh⟩ := (hp.switch hb hq).obtain_data hb
  apply hP.congr_of_eventuallyEq
  have hc : ContinuousAt (fun w : E => a • w) z := continuousAt_const.smul continuousAt_id
  filter_upwards [hh,hc.preimage_mem_nhds ha,eventually_ne_nhds hn] with w hw hw' hn'
  obtain ⟨γ,hγ,_,he⟩ := hw
  have hw'' : a • w ∈ F.D := hw'
  exact ((beam_arc hs (ht.1.trans hta) hta ht.1 hw'' hn').same_record hγ q).trans he
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance recordSmoothTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

include h in
theorem beam_record {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {q : M}
    (hq : beam (A₀).toFlow (ℓ₀ • (u:Space 8)) t ∈ (extChartAt I8 q).source)
    (o : WithOrigin c (A₀)) :
    ContDiffAt ℝ 1 (fun w => recordAt I8 q (beam (A₀).toFlow w) t)
      (ℓ₀ • (u:Space 8)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  have hn : ℓ₀ • (u:Space 8) ≠ 0 := smul_ne_zero hl.ne'
    (norm_pos_iff.mp (by rw [Angle.unit]; norm_num))
  have ha : (A₀).toFlow.D ∈ 𝓝 (r • ℓ₀ • (u:Space 8)) := by
    rw [smul_smul]
    exact domain_open hc c p u h ⟨mul_pos (ht.1.trans hr) hl,
      mul_lt_of_lt_one_left hl hr'⟩
  obtain ⟨B,_,hB,_⟩ := o
  exact hB.phase_smooth (wall_short hc) hz hn ht hr ha hq
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance actualLawTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

def BeamLaw : Prop :=
  ∀ (B : Space 8 → Space 8) (L : Space 8 ≃L[ℝ] Space 8),
    Seed I8 (A₀).toFlow B → HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0 →
    (∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) →
    ∀ s ∈ Ioo 0 ℓ₀, ∀ q : M, (A₀).F (s • (u:Space 8)) ∈ (extChartAt I8 q).source →
      ∀ a, fderiv ℝ (extChartAt I8 q ∘ (A₀).F) (s • (u:Space 8)) (s • a) =
        expected hc c p u h L q a s

theorem of_beam (H : BeamLaw hc c p u h) : InteriorLaw hc c p u h := by
  intro B L hb hd hi s ht q hq G _ he a
  rw [nhdsWithin_eq_nhds.mpr (domain_open hc c p u h ht)] at he
  rw [← he.fderiv_eq]
  exact H B L hb hd hi s ht q hq a
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance linkOnlyTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (o : WithOrigin c (polarAt hc c p))
def link (ox : WithOrigin c (polarAt hc c (X₀ u))) (H : InteriorLaw hc c p u h) : EndpointLink hc c p u h where
  D := projectedD hc c p u h o
  volume := projected_volume hc c p u h o
  e := by
    let ho := Classical.choose_spec (Classical.choose_spec o)
    have h₁ := H _ _ ho.1 ho.2.1 ho.2.2.1
    exact assemble (Height.tangent_dim I8 (X₀ u:M))
      (final_orth hc c p u h) (terminal_orth _) (terminal_angle hc c p u h ox)
      (Z_wall hc c p u h) (sourceMatrix_orth hc c p u h o) (column_inner hc c p u h _ h₁)

theorem TD (ox : WithOrigin c (polarAt hc c (X₀ u))) (H : InteriorLaw hc c p u h) :
    transverse (finalAxes hc c p u h) (terminalBasis (X₀ u)) * projectedD hc c p u h o =
      (J₀).v.J ℓ₀ :=
  (link hc c p u h o ox H).e.endMap
end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance flatReduceTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

def InteriorLaws := ∀ v, ∀ h : v ∈ regularDirs D₀ p, InteriorLaw hc c p v h

theorem recovers_flat (H : InteriorLaws hc c p) (o : WithOrigin c (A₀)) :
    FlatPull hc c p := by
  intro v h hk s hs a b
  let d := radialSolution hc c p v h
  obtain ⟨B,L,hB,hd,hi,_⟩ := o
  have hj := open_pull hc c p v h L (H v h B L hB hd hi) hB hd hi s hs a b
  have hz := jacobi_of_zero d.v d.length (fun t ht => (congrFun d.curvature t).trans (hk t ht)) hs
  rw [hz,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hj
  apply mul_left_cancel₀ (show s^2 ≠ 0 by exact (pow_pos hs.1 2).ne')
  linarith only [hj]

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance beamApplyTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

/-- 原坐标图的行列式绝对值。 -/
theorem true_volume :
    |(projectedD hc c p u h (polarAt_origin hc c p)).det| = |(D₀ p u).det| :=
  projected_volume hc c p u h (polarAt_origin hc c p)

theorem true_projection (H : BeamLaw hc c p u h) :
    transverse (finalAxes hc c p u h) (terminalBasis (X₀ u)) * projectedD hc c p u h (polarAt_origin hc c p) =
      (J₀).v.J ℓ₀ :=
  TD hc c p u h (polarAt_origin hc c p) (polarAt_origin hc c (X₀ u)) (of_beam hc c p u h H)

def actualLinks (H : ∀ v, ∀ hv : v ∈ regularDirs D₀ p, BeamLaw hc c p v hv)
    (v : Dir) (hv : v ∈ regularDirs D₀ p) : EndpointLink hc c p v hv :=
  link hc c p v hv (polarAt_origin hc c p) (polarAt_origin hc c (X₀ v)) (of_beam hc c p v hv (H v hv))

end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## BeamWindow -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 开弦上真实相空间记录的共同时间窗、角向微分的初值与局部变分方程。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance windowTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {r : ℝ} {B : E → E}

theorem Seed.ray_record (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 1 (fun w => recordAt I q (beam F w) t) z ∧
      ∀ᶠ w in 𝓝 z, beam F w t ∈ (extChartAt I q).source := by
  have hr := ht.1.trans ht.2
  have hc : ContDiffAt ℝ 1 (fun w : E => r • w) z := contDiffAt_const.smul contDiffAt_id
  have hk : t/r ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht.1 hr,(div_lt_one hr).mpr ht.2⟩
  have hw : ∀ᶠ w in 𝓝 z, r • w ∈ F.D := hc.continuousAt.preimage_mem_nhds hd
  have he (w : E) : beam F (r • w) (t/r) = beam F w t := by
    simp only [beam,smul_smul,div_mul_cancel₀ _ hr.ne']
  have hm : ∀ᶠ w in 𝓝 z, t • w ∈ F.D := by
    filter_upwards [hw] with w hw'
    simpa only [smul_smul,div_mul_cancel₀ _ hr.ne'] using F.star_D hw' (Ioo_subset_Icc_self hk)
  have hh : ∀ᶠ w in 𝓝 z, beam F w t ∈ (extChartAt I q).source := by
    have h₁ : Tendsto (fun w : E => t • w) (𝓝 z) (𝓝[F.D] (t • z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.smul continuous_id).tendsto _,hm⟩
    exact (((F.cont _ hm.self_of_nhds.1).mono (show F.D ⊆ F.T from fun _ hw' => hw'.1)).tendsto.comp h₁).eventually
      (eventually_mem_set.mpr (extChartAt_source_mem_nhds' hq))
  have hP := h.phase_smooth hs (mem_of_mem_nhds hd) (smul_ne_zero hr.ne' hn)
    hk (a:=1) hk.2 (by simpa only [one_smul] using hd) ((he z).symm ▸ hq)
  have hR := hP.comp z hc
  refine ⟨(hR.fst.prodMk ((contDiffAt_const (c:=r⁻¹)).smul hR.snd)).congr_of_eventuallyEq ?_,hh⟩
  filter_upwards [hw,hh,eventually_ne_nhds hn] with w hw' hq' hn'
  have hγ := beam_arc hs hr ht.2 ht.1 hw' hn'
  have hg := ((hγ.smooth t ⟨ht.1,le_rfl⟩).2.2 q hq').self_of_nhds
  have hd' : GeodesicAt (metricIn I q) (extChartAt I q ∘ beam F w)
      (deriv (extChartAt I q ∘ beam F w)) (t/r*r) := by rw [div_mul_cancel₀ _ hr.ne']; exact hg
  have hv := (hd'.scale (s:=t/r) (u:=r)).1.deriv
  have hfn : (fun s : ℝ => (extChartAt I q ∘ beam F w) (s*r)) =
      extChartAt I q ∘ beam F (r • w) := by
    funext s
    simp only [beam,Function.comp_apply,smul_smul]
  simp only [hfn,div_mul_cancel₀ _ hr.ne'] at hv
  refine Prod.ext (congrArg (extChartAt I q) (he w).symm) ?_
  change deriv (extChartAt I q ∘ beam F w) t =
    r⁻¹ • deriv (extChartAt I q ∘ beam F (r • w)) (t/r)
  rw [hv,inv_smul_smul₀ hr.ne']

def JacobiPhase (g : E → Form E) (Φ : (E × E) × ℝ → E × E)
    (w : (E × E) × ℝ) : Prop :=
  ContDiffAt ℝ 2 Φ w ∧ Runs g Φ w ∧
    let c := fun y => (Φ y).1
    let j := ((0:E × E),(1:ℝ))
    ∀ d : E × E, nabla g c j (nabla g c j (partialD (d,(0:ℝ)) c)) w +
      curvatureForm (gamma g (c w)) (fderiv ℝ (gamma g) (c w))
        (partialD (d,(0:ℝ)) c w) (Φ w).2 (Φ w).2 = 0


omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem ray_chain {f : E → E} {P : E → E × E} {Φ : (E × E) × ℝ → E × E}
    (ht : t ≠ 0) (hP : ContDiffAt ℝ 1 P z) (hΦ : ContDiffAt ℝ 2 Φ (P z,b))
    (he : ∀ᶠ w in 𝓝 z, f (t • w) = (Φ (P w,b)).1) (v : E) :
    fderiv ℝ f (t • z) (t • v) =
      partialD (fderiv ℝ P z v,(0:ℝ)) (fun y => (Φ y).1) (P z,b) := by
  let G := t⁻¹ • ContinuousLinearMap.id ℝ E
  let D := fun w => (P w,b)
  have hD := (hP.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hasFDerivAt_const b z (𝕜:=ℝ))
  have hJ := (hΦ.fst.differentiableAt (by norm_num)).hasFDerivAt.comp z hD
  have hz : G (t • z) = z := inv_smul_smul₀ ht z
  have hJ' : HasFDerivAt ((fun y => (Φ y).1) ∘ D)
      ((fderiv ℝ (fun y => (Φ y).1) (P z,b)).comp ((fderiv ℝ P z).prod 0)) (G (t • z)) := by
    rw [hz]; exact hJ
  have hh := hJ'.comp (t • z) G.hasFDerivAt
  have hl : f =ᶠ[𝓝 (t • z)] (fun y => (Φ y).1) ∘ D ∘ G := by
    have hc : Tendsto G (𝓝 (t • z)) (𝓝 z) := by simpa only [hz] using G.continuous.tendsto (t • z)
    filter_upwards [hc.eventually he] with w hw
    rw [show t • G w = w from smul_inv_smul₀ ht w] at hw
    exact hw
  rw [hl.fderiv_eq]
  change fderiv ℝ (((fun y => (Φ y).1) ∘ D) ∘ G) (t • z) (t • v) = _
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,show G (t • v) = v from inv_smul_smul₀ ht v]
  rfl


omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
omit [FiniteDimensional ℝ E] in
theorem Seed.first_variation (h : Seed I F B) {L : E →L[ℝ] E} (hl : HasFDerivAt B L 0)
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), F.D ∈ 𝓝 (s • z)) (v : E) :
    let V := fun s : ℝ => fderiv ℝ (extChartAt I p ∘ F.F) (s • z) (s • v)
    V 0 = 0 ∧ HasDerivWithinAt V (L v) (Ici 0) 0 ∧
      ∃ W : ℝ → E, ContDiffAt ℝ 1 W 0 ∧ W 0 = L v ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), V s = s • W s := by
  let V := fun s : ℝ => fderiv ℝ (extChartAt I p ∘ F.F) (s • z) (s • v)
  let W := fun s : ℝ => fderiv ℝ B (s • z) v
  have he : V 0 = 0 := by simp [V]
  have hW : W 0 = L v := by simp [W,hl.fderiv]
  have hc : ContDiffAt ℝ 1 (fun s : ℝ => s • z) 0 := contDiffAt_id.smul contDiffAt_const
  have hB := h.1.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hw : ContDiffAt ℝ 1 W 0 :=
    ((show ContDiffAt ℝ 1 (fderiv ℝ B) ((0:ℝ) • z) by rw [zero_smul]; exact hB).comp (f:=fun s : ℝ => s • z) (0:ℝ) hc).clm_apply contDiffAt_const
  have ht : Tendsto (fun s : ℝ => s • z) (𝓝[>] (0:ℝ)) (𝓝 (0:E)) := by
    simpa only [zero_smul] using hc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have h₀ := eventually_nhdsWithin_iff.mp h.2
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), V s = s • W s := by
    filter_upwards [hd,ht.eventually (eventually_eventually_nhds.mpr h₀)] with s hs hk
    have hG : extChartAt I p ∘ F.F =ᶠ[𝓝 (s • z)] B := by
      filter_upwards [hs,hk] with x hx hx'
      exact (hx' hx).2.1
    simp only [V,W,hG.fderiv_eq,map_smul]
  have hV : HasDerivAt (fun s : ℝ => s • W s) (L v) 0 := by
    simpa only [one_smul,zero_smul,hW,add_zero,zero_add] using
      (hasDerivAt_id' (0:ℝ)).smul (hw.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨he,hV.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp),W,hw,hW,hh⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp hh)] with s hs he'
  rcases (show 0 ≤ s from hs).eq_or_lt with h₁|h₁
  · subst s; simp
  · exact he' h₁

/-- 同一窗口在起始时刻以后的任意紧子段内都能拼接，并且给出相同的真实记录。 -/
theorem Seed.flow_window (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) :
    ∃ a ∈ Ioo 0 t, ∃ Φ : (E × E) × ℝ → E × E,
      let P := fun w => recordAt I q (beam F w) a
      ContDiffAt ℝ 1 P z ∧
      ∀ᶠ y in 𝓝 (z,t), let w := y.1; let s := y.2;
        recordAt I q (beam F w) s = Φ (P w,s-a) ∧ (∀ᶠ y' in 𝓝 (P w,s-a), JacobiPhase g Φ y' ∧ MetricAt g (Φ y').1) := by
  let U := interior (extChartAt I q).target
  let X := recordAt I q (beam F z) t
  have hr := ht.1.trans ht.2
  have hγ := beam_arc hs hr ht.2 ht.1 (mem_of_mem_nhds hd) hn
  have hk := hγ.smooth t ⟨ht.1,le_rfl⟩
  have hU : U ∈ 𝓝 X.1 := isOpen_interior.mem_nhds (chart_open_at hq hk.2.1)
  obtain ⟨Φ,hΦ⟩ := flow_jacobi (x:=X.1) hg h3 X.2
  have he : Φ (X,0) = X := hΦ.self_of_nhds.2.1.1
  have hc : Tendsto (fun y => (Φ y).1) (𝓝 (X,0)) (𝓝 X.1) := by
    simpa only [he] using (show ContinuousAt Φ (X,0) from hΦ.self_of_nhds.1.continuousAt).fst.tendsto
  have H : ∀ᶠ y in 𝓝 (X,(0:ℝ)), JacobiPhase g Φ y ∧ (Φ y).1 ∈ U ∧ MetricAt g (Φ y).1 :=
    hΦ.and ((hc.eventually (eventually_mem_set.mpr hU)).and (hc.eventually hg.eventually))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_eventually_nhds.mpr H)
  have hx : ∀ᶠ a in 𝓝 t, dist (recordAt I q (beam F z) a) X < δ :=
    (hk.record hq).preimage_mem_nhds (ball_mem_nhds _ hδ)
  have hq' := hk.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)
  obtain ⟨a,ha,ha',ha'',hq''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).and
    (((eventually_mem_set.mpr (Ioi_mem_nhds (show t-δ < t by linarith))).and
      (hx.and (eventually_mem_set.mpr hq'))).filter_mono nhdsWithin_le_nhds)).exists
  let P := fun w => recordAt I q (beam F w) a
  have hta : t < a+δ := by linarith [show t-δ < a from ha']
  obtain ⟨hP,hQ⟩ := h.ray_record hs hn hd ⟨ha.1,ha.2.trans ht.2⟩ hq''
  have hw : ∀ᶠ w in 𝓝 z, r • w ∈ F.D :=
    (continuous_const.smul continuous_id : Continuous (fun w : E => r • w)).continuousAt.preimage_mem_nhds hd
  have hN : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ r • w ∈ F.D ∧ beam F w a ∈ (extChartAt I q).source ∧
      P w ∈ ball X δ := (eventually_ne_nhds hn).and (hw.and (hQ.and
        (eventually_mem_set.mpr (hP.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ha'')))))
  refine ⟨a,ha,Φ,hP,?_⟩
  filter_upwards [continuousAt_fst.eventually hN,
    continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds ha.2 ht.2),
    continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hta)] with y hy hy' hy''
  let w := y.1
  let s := y.2
  have has : a < s := hy'.1
  have hsr : s < r := hy'.2
  have hsδ : s < a+δ := hy''
  let Y := fun l : ℝ => Φ (P w,l-a)
  have hY (l : ℝ) (hl : |l-a| < δ) :
      JacobiPhase g Φ (P w,l-a) ∧ (Y l).1 ∈ U ∧ MetricAt g (Y l).1 := by
    apply Eventually.self_of_nhds (hb (P w,l-a) ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy.2.2.2,by simpa only [Real.dist_eq,sub_zero] using hl⟩
  have hδ' (l : ℝ) (hl : l ∈ Icc a s) : |l-a| < δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
    linarith [hl.2]
  have hA := beam_arc hs hr (ha.2.trans ht.2) ha.1 hy.2.1 hy.1
  have hB := beam_arc hs hr hsr (ha.1.trans has) hy.2.1 hy.1
  have h0 : Y a = P w := by
    have h0' := (hY a (by simpa using hδ)).1.2.1.1
    simpa only [Y,sub_self] using h0'
  have hh (l : ℝ) (hl : l ∈ Icc a s) : ∀ᶠ b in 𝓝 l, MetricAt g (Y b).1 ∧
      GeodesicAt g (fun v => (Y v).1) (fun v => (Y v).2) b := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually
      (gt_mem_nhds (hδ' l hl))] with b h'
    have h₁ := hY b h'
    exact ⟨h₁.2.2,GeodesicAt.move (s:=b) (u:=a)
      (c:=fun u => (Φ (P w,u)).1) (v:=fun u => (Φ (P w,u)).2) h₁.1.2.1.2⟩
  obtain ⟨η,hη,_,heη⟩ := hA.splice (g:=g) (x:=fun v => (Y v).1) (v:=fun v => (Y v).2)
    hy.2.2.1 hge h0.symm has.le hh (fun v hv => (hY v (hδ' v hv)).2.1)
  refine ⟨(hB.same_record hη q).trans heη,?_⟩
  have hb' : (P w,s-a) ∈ ball (X,(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy.2.2.2,by simpa only [Real.dist_eq,sub_zero] using hδ' s (right_mem_Icc.mpr has.le)⟩
  exact (hb _ hb').mono fun _ hh' => ⟨hh'.1,hh'.2.2⟩

theorem Seed.variation_window (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) :
    ∃ a ∈ Ioo 0 t, ∃ Φ : (E × E) × ℝ → E × E,
      let P := fun w => recordAt I q (beam F w) a
      ContDiffAt ℝ 1 P z ∧ ∀ᶠ s in 𝓝 t,
        recordAt I q (beam F z) s = Φ (P z,s-a) ∧ (∀ᶠ y' in 𝓝 (P z,s-a), JacobiPhase g Φ y' ∧ MetricAt g (Φ y').1) ∧
        ∀ v, fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v) =
          partialD (fderiv ℝ P z v,(0:ℝ)) (fun y => (Φ y).1) (P z,s-a) := by
  obtain ⟨a,ha,Φ,hP,hY⟩ := h.flow_window hs hn hd ht hq hge hg h3
  let P := fun w => recordAt I q (beam F w) a
  refine ⟨a,ha,Φ,hP,?_⟩
  have hh := eventually_eventually_nhds.mpr hY
  have hc : ContinuousAt (fun s : ℝ => (z,s)) t := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually hh,Ioi_mem_nhds ht.1] with s h₁ h₂
  have hw : ContinuousAt (fun w : E => (w,s)) z := continuousAt_id.prodMk_nhds continuousAt_const
  have he := hw.eventually h₁
  obtain ⟨he₁,he₂⟩ := he.self_of_nhds
  exact ⟨he₁,he₂,fun v => ray_chain (f:=extChartAt I q ∘ F.F) (P:=P) (Φ:=Φ)
    (b:=s-a) (show 0 < s from h₂).ne' hP he₂.self_of_nhds.1.1 (he.mono fun _ hy => congrArg Prod.fst hy.1) v⟩


def JacobiSystem (g : E → Form E) (x v Y Z : ℝ → E) (s : ℝ) : Prop :=
  HasDerivAt Y (Z s - gamma g (x s) (v s) (Y s)) s ∧
  HasDerivAt Z (-curvatureForm (gamma g (x s)) (fderiv ℝ (gamma g) (x s))
    (Y s) (v s) (v s) - gamma g (x s) (v s) (Z s)) s

theorem JacobiPhase.slice {g : E → Form E} {Φ : (E × E) × ℝ → E × E}
    {X : E × E} (d : E × E)
    (H : ∀ᶠ y in 𝓝 (X,t-a), JacobiPhase g Φ y ∧ MetricAt g (Φ y).1) :
    let c := fun y => (Φ y).1
    let j := ((0:E × E),(1:ℝ))
    let i := (d,(0:ℝ))
    let A := fun s => (X,s-a)
    JacobiSystem g (fun s => c (A s)) (fun s => (Φ (A s)).2)
      (partialD i c ∘ A) (nabla g c j (partialD i c) ∘ A) t := by
  let c := fun y => (Φ y).1
  let V := fun y => (Φ y).2
  let j := ((0:E × E),(1:ℝ))
  let i := (d,(0:ℝ))
  let A := fun s => (X,s-a)
  have hA : HasDerivAt A j t := (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' t).sub_const a)
  obtain ⟨⟨hΦ,_,hj⟩,hg⟩ := H.self_of_nhds
  have he : partialD j c =ᶠ[𝓝 (A t)] V :=
    H.mono fun _ h => time_phase h.1.1.fst h.1.2.1.2.1
  have he' : nabla g c j (partialD i c) =ᶠ[𝓝 (A t)] nabla g c i V := by
    filter_upwards [H,eventually_eventually_nhds.mpr he] with y hy hy'
    have e : partialD j c =ᶠ[𝓝 y] V := hy'
    exact (exchange (c:=c) hy.2 hy.1.1.fst j i).trans (nabla_local e g c i)
  have hZ : ContDiffAt ℝ 1 (nabla g c j (partialD i c)) (A t) :=
    (nabla_diff (c:=c) (W:=V) hg hΦ.fst hΦ.snd i).congr_of_eventuallyEq he'
  have hY : ContDiffAt ℝ 1 (partialD i c) (A t) := partialD_smooth i hΦ.fst
  have hd (W : (E × E) × ℝ → E) (hw : ContDiffAt ℝ 1 W (A t)) :
      HasDerivAt (W ∘ A) (nabla g c j W (A t) - gamma g (c (A t)) (V (A t)) (W (A t))) t := by
    rw [nabla,he.eq_of_nhds,add_sub_cancel_right]
    exact (hw.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t hA
  refine ⟨hd _ hY,?_⟩
  have h₂ := hd _ hZ
  have hk : nabla g c j (nabla g c j (partialD i c)) (A t) =
      -curvatureForm (gamma g (c (A t))) (fderiv ℝ (gamma g) (c (A t)))
        (partialD i c (A t)) (V (A t)) (V (A t)) :=
    eq_neg_of_add_eq_zero_left (hj d)
  rw [hk] at h₂
  exact h₂


theorem Seed.jacobi_system (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) (v : E) :
    let x := extChartAt I q ∘ beam F z
    let Y := fun s : ℝ => fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v)
    ∃ Z, ∀ᶠ s in 𝓝 t, JacobiSystem g x (deriv x) Y Z s := by
  obtain ⟨a,_,Φ,_,hY⟩ := h.variation_window hs hn hd ht hq hge hg h3
  let P := fun w => recordAt I q (beam F w) a
  let A := fun s => (P z,s-a)
  let c := fun y => (Φ y).1
  let j := ((0:E × E),(1:ℝ))
  let i := (fderiv ℝ P z v,(0:ℝ))
  let Y := fun s : ℝ => fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v)
  let x := extChartAt I q ∘ beam F z
  let Z := nabla g c j (partialD i c) ∘ A
  refine ⟨Z,?_⟩
  have he : Y =ᶠ[𝓝 t] partialD i c ∘ A := hY.mono fun _ hh => hh.2.2 v
  filter_upwards [hY,eventually_eventually_nhds.mpr he] with s hh he'
  have h₁ : Y =ᶠ[𝓝 s] partialD i c ∘ A := he'
  have h₂ : x s = c (A s) := congrArg Prod.fst hh.1
  have h₃ : deriv x s = (Φ (A s)).2 := congrArg Prod.snd hh.1
  obtain ⟨hy,hz⟩ := JacobiPhase.slice (a:=a) (t:=s) (X:=P z) (fderiv ℝ P z v) hh.2.1
  change JacobiSystem g x (deriv x) Y Z s
  rw [JacobiSystem,h₂,h₃,h₁.eq_of_nhds]
  exact ⟨hy.congr_of_eventuallyEq h₁,hz⟩

end BoundaryArea.LC
end
end

/-! ## BeamUnique -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 协变 Jacobi 初值问题的单侧唯一性。只使用开段方程和初始状态的右极限。 -/
noncomputable section
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


theorem same_from_right {A : ℝ → E →L[ℝ] E} {f k : ℝ → E}
    {L : E →L[ℝ] E} {c : E} (hA : Tendsto A (𝓝[>] a) (𝓝 L))
    (hf : Tendsto f (𝓝[>] a) (𝓝 c)) (hk : Tendsto k (𝓝[>] a) (𝓝 c))
    (h₁ : ∀ᶠ s in 𝓝[>] a, HasDerivAt f (A s (f s)) s)
    (h₂ : ∀ᶠ s in 𝓝[>] a, HasDerivAt k (A s (k s)) s) :
    f =ᶠ[𝓝[>] a] k := by
  let C : ℝ≥0 := ⟨‖L‖+1,by positivity⟩
  have hm : ∀ᶠ s in 𝓝[>] a, ‖A s‖ < (C:ℝ) :=
    hA.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖+1 by linarith))
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm.and (h₁.and h₂))
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have ht : Tendsto (fun u => dist (f u) (k u) * Real.exp (C * (s-u))) (𝓝[>] a) (𝓝 0) := by
    have hu : Tendsto (fun u => u) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
    simpa only [dist_self,zero_mul] using
      (hf.dist hk).mul (tendsto_const_nhds (x:=(C:ℝ)) |>.mul (tendsto_const_nhds (x:=s) |>.sub hu) |>.rexp)
  apply dist_le_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hs.1] with u hu
  have h (v : ℝ) (hv : v ∈ Icc u s) := H (Icc_subset_Ioo hu.1 hs.2 hv)
  refine dist_le_of_trajectories_ODE_of_mem (s:=fun _ => univ) (v:=fun v => A v)
    (fun v hv => (ContinuousLinearMap.opNorm_le_iff_lipschitz.mp
      (h v (Ico_subset_Icc_self hv)).1.le).lipschitzOnWith)
    (fun v hv => (h v hv).2.1.continuousAt.continuousWithinAt)
    (fun v hv => (h v (Ico_subset_Icc_self hv)).2.1.hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun v hv => (h v hv).2.2.continuousAt.continuousWithinAt)
    (fun v hv => (h v (Ico_subset_Icc_self hv)).2.2.hasDerivWithinAt) (fun _ _ => mem_univ _)
    le_rfl s (right_mem_Icc.mpr hu.2.le)

end BoundaryArea.LC
end

noncomputable section
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


def jacobiBlock (A : Symbols E) (B : Three E) (v : E) : (E × E) →L[ℝ] (E × E) :=
  let pr₁ := ContinuousLinearMap.fst ℝ E E
  let ρ := ContinuousLinearMap.snd ℝ E E
  let R := ((curvatureForm A B).flip v).flip v
  (ρ - (A v).comp pr₁).prod ((-R).comp pr₁ - (A v).comp ρ)

theorem jacobiBlock_apply (A : Symbols E) (B : Three E) (v : E) (w : E × E) :
    jacobiBlock A B v w =
      (w.2 - A v w.1,-curvatureForm A B w.1 v v - A v w.2) := rfl

theorem JacobiSystem.state (h : JacobiSystem g x v Y Z t) :
    HasDerivAt (fun s => (Y s,Z s))
      (jacobiBlock (gamma g (x t)) (fderiv ℝ (gamma g) (x t)) (v t) (Y t,Z t)) t :=
  h.1.prodMk h.2

theorem block_cont [FiniteDimensional ℝ E] :
    Continuous (fun p : (Symbols E × Three E) × E => jacobiBlock p.1.1 p.1.2 p.2) := by
  apply continuous_clm_apply.mpr
  intro w
  have hA : Continuous (fun p : (Symbols E × Three E) × E => p.1.1) := continuous_fst.fst
  have hB : Continuous (fun p : (Symbols E × Three E) × E => p.1.2) := continuous_fst.snd
  have hV : Continuous (fun p : (Symbols E × Three E) × E => p.2) := continuous_snd
  have h₁ := (((hB.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) hV).add
    ((hA.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) hV))
  have h₂ := (((hB.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV).add
    ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) ((hA.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV))
  simp only [jacobiBlock_apply]
  exact ((continuous_const (y:=w.2)).sub ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1)))).prodMk
    ((h₁.sub h₂).neg.sub ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) continuous_const))

def covRate (g : E → Form E) (x v Y : ℝ → E) (s : ℝ) :=
  deriv Y s + gamma g (x s) (v s) (Y s)

theorem JacobiSystem.rate_eq (h : JacobiSystem g x v Y Z t) :
    covRate g x v Y t = Z t := by
  rw [covRate,h.1.deriv,sub_add_cancel]

theorem JacobiSystem.canonical
    (H : ∃ Z, ∀ᶠ s in 𝓝 t, JacobiSystem g x v Y Z s) :
    JacobiSystem g x v Y (covRate g x v Y) t := by
  obtain ⟨Z,hZ⟩ := H
  have h := hZ.self_of_nhds
  have he : covRate g x v Y =ᶠ[𝓝 t] Z := hZ.mono fun _ hh => hh.rate_eq
  rw [JacobiSystem,h.rate_eq]
  exact ⟨h.1,h.2.congr_of_eventuallyEq he⟩

theorem JacobiSystem.right_unique [FiniteDimensional ℝ E]
    {x₀ v₀ y₀ z₀ : E} (hg : MetricAt g x₀)
    (hx : Tendsto x (𝓝[>] a) (𝓝 x₀)) (hv : Tendsto v (𝓝[>] a) (𝓝 v₀))
    (hy : Tendsto Y (𝓝[>] a) (𝓝 y₀)) (hz : Tendsto Z (𝓝[>] a) (𝓝 z₀))
    (hw : Tendsto W (𝓝[>] a) (𝓝 y₀)) (hu : Tendsto U (𝓝[>] a) (𝓝 z₀))
    (h : ∀ᶠ s in 𝓝[>] a, JacobiSystem g x v Y Z s)
    (k : ∀ᶠ s in 𝓝[>] a, JacobiSystem g x v W U s) :
    Y =ᶠ[𝓝[>] a] W := by
  have hA := hg.regular.continuousAt.tendsto.comp hx
  have hB := (hg.regular.fderiv_right (m:=0) (by simp)).continuousAt.tendsto.comp hx
  have hh := (block_cont (E:=E)).continuousAt.tendsto.comp ((hA.prodMk_nhds hB).prodMk_nhds hv)
  have he := same_from_right hh (hy.prodMk_nhds hz) (hw.prodMk_nhds hu)
    (h.mono fun _ h' => h'.state) (k.mono fun _ k' => k'.state)
  exact he.mono fun _ h' => congrArg Prod.fst h'

theorem JacobiSystem.continue_right [FiniteDimensional ℝ E] (hg : MetricAt g (x a))
    (hx : ContinuousAt x a) (hv : ContinuousAt v a)
    (h : ∀ᶠ s in 𝓝 a, JacobiSystem g x v Y Z s)
    (k : ∀ᶠ s in 𝓝 a, JacobiSystem g x v W U s)
    (he : Y =ᶠ[𝓝[<] a] W) :
    Y a = W a ∧ Y =ᶠ[𝓝[>] a] W := by
  obtain ⟨hY,hZ⟩ := h.self_of_nhds
  obtain ⟨hW,hU⟩ := k.self_of_nhds
  have he' := tendsto_nhds_unique_of_eventuallyEq
    (hY.continuousAt.continuousWithinAt (s:=Iio a))
    (hW.continuousAt.continuousWithinAt (s:=Iio a)) he
  have hl : Y =ᶠ[𝓝[≤] a] W := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp he)] with s hs hs'
    rcases (show s ≤ a from hs).eq_or_lt with rfl|h'
    · exact he'
    · exact hs' h'
  have h₀ := left_speed hl hY hW
  rw [he'] at h₀
  have h₁ : Z a = U a := sub_left_inj.mp h₀
  refine ⟨he',?_⟩
  exact JacobiSystem.right_unique hg hx.continuousWithinAt hv.continuousWithinAt
    hY.continuousAt.continuousWithinAt hZ.continuousAt.continuousWithinAt
    (by rw [he']; exact hW.continuousAt.continuousWithinAt)
    (by rw [h₁]; exact hU.continuousAt.continuousWithinAt)
    (h.filter_mono nhdsWithin_le_nhds) (k.filter_mono nhdsWithin_le_nhds)

theorem interval_forward {P : ℝ → Prop} (h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), P s)
    (h : ∀ t ∈ Ioo (0:ℝ) b, (∀ᶠ s in 𝓝[<] t, P s) → P t ∧ ∀ᶠ s in 𝓝[>] t, P s) :
    ∀ t ∈ Ioo (0:ℝ) b, P t := by
  intro t ht
  by_contra hh
  let B := {s | s ∈ Ioo 0 b ∧ ¬ P s}
  have hn : B.Nonempty := ⟨t,ht,hh⟩
  obtain ⟨r,hr,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  have hl : r ∈ lowerBounds B := fun _ hy =>
    le_of_not_gt (fun h' => hy.2 (hP ⟨hy.1.1,h'⟩))
  let a := sInf B
  have ha : a ∈ Ioo 0 b :=
    ⟨hr.trans_le (le_csInf hn hl),(csInf_le ⟨r,hl⟩ (show t ∈ B from ⟨ht,hh⟩)).trans_lt ht.2⟩
  have hL : ∀ᶠ s in 𝓝[<] a, P s := by
    filter_upwards [Ioo_mem_nhdsLT ha.1] with s hs
    by_contra h'
    exact hs.2.not_ge (csInf_le ⟨r,hl⟩ (show s ∈ B from ⟨⟨hs.1,hs.2.trans ha.2⟩,h'⟩))
  obtain ⟨he,hR⟩ := h a ha hL
  obtain ⟨q,hq,hQ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hR
  have hq' : q ∈ lowerBounds B := by
    intro s hs
    have hs' : a ≤ s := csInf_le ⟨r,hl⟩ hs
    apply le_of_not_gt
    intro h'
    exact hs.2 (hs'.eq_or_lt.elim (fun e => e ▸ he) (fun h'' => hQ ⟨h'',h'⟩))
  exact hq.not_ge (le_csInf hn hq')

theorem rate_limit [FiniteDimensional ℝ E] {x₀ v₀ w₀ : E} (hg : MetricAt g x₀)
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 x₀)) (hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 v₀))
    (h : ∃ W : ℝ → E, ContDiffAt ℝ 1 W 0 ∧ W 0 = w₀ ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), Y s = s • W s) :
    Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (covRate g x v Y) (𝓝[>] (0:ℝ)) (𝓝 w₀) := by
  obtain ⟨W,hw,h₀,he⟩ := h
  let f := fun s : ℝ => s • W s
  have hf : ContDiffAt ℝ 1 f 0 := contDiffAt_id.smul hw
  have hd : deriv f 0 = w₀ := by
    simpa only [one_smul,zero_smul,h₀,add_zero,zero_add] using
      ((hasDerivAt_id' (0:ℝ)).smul (hw.differentiableAt le_rfl).hasDerivAt).deriv
  have hc : ContinuousAt (deriv f) 0 :=
    (hf.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  have he' : ∀ᶠ s in 𝓝[>] (0:ℝ), Y =ᶠ[𝓝 s] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he))] with s hs hs'
    filter_upwards [Ioi_mem_nhds (show 0 < s from hs),hs'] with u hu hu'
    exact hu' hu
  have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' := (hf.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
    rw [show f 0 = 0 from zero_smul ℝ _] at h'
    exact h'.congr' (he.mono fun _ h' => h'.symm)
  have hd' : Tendsto (deriv Y) (𝓝[>] (0:ℝ)) (𝓝 w₀) := by
    rw [← hd]
    exact hc.continuousWithinAt.tendsto.congr' (he'.mono fun _ h' => h'.deriv_eq.symm)
  have hΓ : Continuous (fun y : (Symbols E × E) × E => y.1.1 y.1.2 y.2) :=
    (continuous_fst.fst.clm_apply (𝕜:=ℝ) continuous_fst.snd).clm_apply continuous_snd
  have h' := hΓ.continuousAt.tendsto.comp
    (((hg.regular.continuousAt.tendsto.comp hx).prodMk_nhds hv).prodMk_nhds hy)
  refine ⟨hy,?_⟩
  simpa only [map_zero,add_zero] using hd'.add h'

end BoundaryArea.LC
end
end

/-! ## BeamModel -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 沿弦标架中径向场和横向场的和满足与真实角向微分相同的一阶方程。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


theorem JacobiSystem.add_radial (h : JacobiSystem g x v Y Z t) (b : ℝ)
    {e : ℝ → E} (he : HasDerivAt e (-gamma g (x t) (v t) (e t)) t) (hv : e t = v t) :
    JacobiSystem g x v (fun s => (s*b) • e s + Y s) (fun s => b • e s + Z s) t := by
  have h₁ := (((hasDerivAt_id' t).mul_const b).smul he).add h.1
  have h₂ := (he.const_smul b).add h.2
  refine ⟨?_,?_⟩
  · convert h₁ using 1
    simp only [map_add,map_smul,one_mul,smul_neg]
    abel
  · convert h₂ using 1
    simp only [hv,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      equal_slots,smul_zero,zero_add,smul_neg]
    abel

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoF1 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace ChordJacobi
variable (d : ChordJacobi γ L)

def combined (q : M) (b : ℝ) (w : Coeff 7) (s : ℝ) :=
  (s*b) • alongChart I8 γ q (d.vec 0) s + alongChart I8 γ q (d.field w) s

def combinedRate (q : M) (b : ℝ) (w : Coeff 7) (s : ℝ) :=
  b • alongChart I8 γ q (d.vec 0) s + alongChart I8 γ q (d.rate w) s

theorem combined_cont (q : M) (hq : γ t ∈ (extChartAt I8 q).source) (ht : t ∈ Icc 0 L)
    (b : ℝ) (w : Coeff 7) :
    ContinuousWithinAt (d.combined q b w) (Icc 0 L) t ∧
    ContinuousWithinAt (d.combinedRate q b w) (Icc 0 L) t := by
  have hv := (d.parallel 0 t ht q hq).continuousWithinAt
  obtain ⟨h₁,h₂⟩ := d.equation ht w
  exact ⟨((continuousWithinAt_id.mul continuousWithinAt_const).smul hv).add
    (h₁ q hq).continuousWithinAt,(continuousWithinAt_const.smul hv).add
    (h₂ q hq).continuousWithinAt⟩

theorem radial_coordinates {q : M} (hq : γ t ∈ (extChartAt I8 q).source)
    {g : Space 8 → Form (Space 8)} (he : EqOn g (metricIn I8 q) (range I8))
    (hg : MetricAt g (extChartAt I8 q (γ t))) (X : ∀ s, TangentSpace I8 (γ s)) :
    let V := d.vec 0
    let A := gamma g (extChartAt I8 q (γ t))
    let B := fderiv ℝ (gamma g) (extChartAt I8 q (γ t))
    (trivAt I8 q).continuousLinearMapAt ℝ (γ t) (operator I8 (γ t) (V t) (X t)) =
      curvatureForm A B (alongChart I8 γ q X t)
        (alongChart I8 γ q V t) (alongChart I8 γ q V t) := by
  have h (W : ∀ s, TangentSpace I8 (γ s)) :
      liftAt I8 q (γ t) (alongChart I8 γ q W t) = W t :=
    (trivAt I8 q).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hq) _
  have hh := riemann_in_chart hq (alongChart I8 γ q X t) (alongChart I8 γ q (d.vec 0) t)
    (alongChart I8 γ q (d.vec 0) t)
  rw [h,h,← operator_riemann,curvature_extension (x:=extChartAt I8 q (γ t)) he (I8).uniqueDiffOn (mem_range_self _) hg] at hh
  dsimp only
  rw [hh]
  exact (trivAt I8 q).continuousLinearMapAt_symmL (R:=ℝ) (in_triv hq) _

end ChordJacobi

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoF2 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M]
namespace ChordJacobi
variable (d : ChordJacobi γ L)
variable {q : M}

theorem vec_velocity (ht : t ∈ Ioo 0 L) (hq : γ t ∈ (extChartAt I8 q).source) :
    alongChart I8 γ q (d.vec 0) t = deriv (extChartAt I8 q ∘ γ) t := by
  have hm := segment_geodesic d.unit ht d.inside
  rw [(hm.1 q hq).1.deriv,alongChart,d.actual t ht]

theorem combined_system (ht : t ∈ Ioo 0 L) (hq : γ t ∈ (extChartAt I8 q).source)
    {g : Space 8 → Form (Space 8)} (he : EqOn g (metricIn I8 q) (range I8))
    (hg : MetricAt g (extChartAt I8 q (γ t))) (b : ℝ) (w : Coeff 7) :
    let x := extChartAt I8 q ∘ γ
    JacobiSystem g x (deriv x) (d.combined q b w) (d.combinedRate q b w) t := by
  have h : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h' := Ioo_subset_Icc_self ht
  have hΓ := gamma_extension (x:=extChartAt I8 q (γ t)) he (I8).uniqueDiffOn (mem_range_self _) hg
  have hE := (d.parallel 0 t h' q hq).hasDerivAt h
  rw [derivWithin_of_mem_nhds h,hΓ] at hE
  have hV := d.vec_velocity ht hq
  obtain ⟨h₁,h₂⟩ := d.equation h' w
  have hy := (h₁ q hq).hasDerivAt h
  have hz := (h₂ q hq).hasDerivAt h
  rw [derivWithin_of_mem_nhds h,hΓ] at hy hz
  have hR := d.radial_coordinates hq he hg (d.field w)
  dsimp only at hR
  rw [← d.tangent t,map_neg,hR,hV] at hz
  have hj : JacobiSystem g (extChartAt I8 q ∘ γ) (deriv (extChartAt I8 q ∘ γ))
      (alongChart I8 γ q (d.field w)) (alongChart I8 γ q (d.rate w)) t := ⟨hy,hz⟩
  exact hj.add_radial b hE hV

end ChordJacobi

end BoundaryArea.Eight
end
end

/-! ## BeamCompare -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 初始等式、换图和沿开弦的继续。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM1 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 8) p} {z : Space 8}
    (d : ChordJacobi (beam F z) L)
    {B : Space 8 → Space 8}
local notation "σ" => beam F z
variable (v : Space 8) (b : ℝ) (w : Coeff 7)

def rawColumn (F : Flow (Space 8) p) (z : Space 8) (q : M) (v : Space 8) (s : ℝ) :=
  fderiv ℝ (extChartAt I8 q ∘ F.F) (s • z) (s • v)

def agreesAt (s : ℝ) : Prop :=
  ∀ q : M, σ s ∈ (extChartAt I8 q).source →
    rawColumn F z q v s = d.combined q b w s

omit [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
omit [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem column_chart {q : M} (hq : σ t ∈ (extChartAt I8 q).source)
    (ho : F.D ∈ 𝓝 (t • z)) (hd : DifferentiableAt ℝ (extChartAt I8 (σ t) ∘ F.F) (t • z)) :
    HasFDerivAt (extChartAt I8 q ∘ F.F)
      ((tangentCoordChange I8 (σ t) q (σ t)).comp
        (fderiv ℝ (extChartAt I8 (σ t) ∘ F.F) (t • z))) (t • z) := by
  have hT : F.T ∈ 𝓝 (t • z) := mem_of_superset ho fun _ hh => hh.1
  have hc := (F.cont _ (mem_of_mem_nhds hT)).continuousAt hT
  have hp : σ t ∈ (extChartAt I8 (σ t)).source := mem_extChartAt_source _
  have h := hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩
  apply (h.comp_hasFDerivAt (t:=range I8) (t • z) hd.hasFDerivAt
    (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with u hu
  simp only [Function.comp_apply,(extChartAt I8 (σ t)).left_inv hu]

omit [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
theorem switch_column {q : M} (hq : σ t ∈ (extChartAt I8 q).source)
    (ho : F.D ∈ 𝓝 (t • z)) (hd : DifferentiableAt ℝ (extChartAt I8 (σ t) ∘ F.F) (t • z))
    (he : rawColumn F z q v t = d.combined q b w t) : d.agreesAt v b w t := by
  have hT : F.T ∈ 𝓝 (t • z) := mem_of_superset ho fun _ hh => hh.1
  have hc := (F.cont _ (mem_of_mem_nhds hT)).continuousAt hT
  intro y hy
  have h₁ := (column_chart hq ho hd).differentiableAt
  have hk := hasFDerivWithinAt_tangentCoordChange ⟨hq,hy⟩
  have hh : HasFDerivAt (extChartAt I8 y ∘ F.F)
      ((tangentCoordChange I8 q y (σ t)).comp
        (fderiv ℝ (extChartAt I8 q ∘ F.F) (t • z))) (t • z) := by
    apply (hk.comp_hasFDerivAt (t:=range I8) (t • z) h₁.hasFDerivAt
      (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)] with u hu
    simp only [Function.comp_apply,(extChartAt I8 q).left_inv hu]
  unfold rawColumn at he ⊢
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,he]
  rw [combined,combined,map_add,map_smul,chart_components hq hy (d.vec 0),
    chart_components hq hy (d.field w)]

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM2 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 8) p} {z : Space 8}
    (d : ChordJacobi (beam F z) L)
    {B : Space 8 → Space 8}
local notation "σ" => beam F z
variable (v : Space 8) (b : ℝ) (w : Coeff 7)

theorem two_systems (h : Seed I8 F B) (hs : ShortCharts ((I8).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (ht : t ∈ Icc 0 L) (q : M) (hq : σ t ∈ (extChartAt I8 q).source)
    {g : Space 8 → Form (Space 8)} (he : EqOn g (metricIn I8 q) (range I8))
    (hg : MetricAt g (extChartAt I8 q (σ t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I8 q (σ t))) :
    let x := extChartAt I8 q ∘ σ
    let Y := rawColumn F z q v
    ∀ᶠ s in 𝓝[Ioo 0 L] t, σ s ∈ (extChartAt I8 q).source ∧
      JacobiSystem g x (deriv x) Y (covRate g x (deriv x) Y) s ∧
      JacobiSystem g x (deriv x) (d.combined q b w) (d.combinedRate q b w) s := by
  have hc := (d.unit.cont t ht).mono Ioo_subset_Icc_self
  have hx := (continuousAt_extChartAt' hq).comp_continuousWithinAt hc
  filter_upwards [self_mem_nhdsWithin,hc.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq),
    hx.eventually hg.eventually,hx.eventually (h3.eventually (by norm_num))] with s hu hp hm hd
  obtain ⟨r,hr,hr'⟩ := exists_between hu.2
  have hr₀ := hu.1.trans hr
  have hY := h.jacobi_system hs hn (ho r ⟨hr₀,hr'⟩) ⟨hu.1,hr⟩ hp he hm hd v
  exact ⟨hp,JacobiSystem.canonical hY,d.combined_system hu hp he hm b w⟩

omit [IsRiemannianManifold I8 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y)] in
theorem eq_chart (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I8 (σ s) ∘ F.F) (s • z))
    (ht : t ∈ Icc 0 L) (q : M) (hq : σ t ∈ (extChartAt I8 q).source)
    (h : rawColumn F z q v =ᶠ[𝓝[>] t] d.combined q b w) (hlt : t < L) :
    ∀ᶠ s in 𝓝[>] t, d.agreesAt v b w s := by
  have hc := (d.unit.cont t ht).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq)
  filter_upwards [Ioo_mem_nhdsGT hlt,h,mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hc))] with s hs he hm
  have h' : s ∈ Ioo 0 L := ⟨ht.1.trans_lt hs.1,hs.2⟩
  exact d.switch_column v b w (hm (Ioo_subset_Icc_self h')) (ho s h') (hd s h') he

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM3 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 8) p} {z : Space 8}
    (d : ChordJacobi (beam F z) L)
    {B : Space 8 → Space 8}
local notation "σ" => beam F z
variable (v : Space 8) (b : ℝ) (w : Coeff 7)

theorem first_equal (h : Seed I8 F B) (hs : ShortCharts ((I8).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I8 (σ s) ∘ F.F) (s • z))
    {A : Space 8 →L[ℝ] Space 8} (hA : HasFDerivAt B A 0)
    (hR : d.combinedRate p b w 0 = A v) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), d.agreesAt v b w s := by
  have h₀ : σ 0 = p := by simp only [beam,zero_smul,F.origin]
  have hp : σ 0 ∈ (extChartAt I8 p).source := by rw [h₀]; exact mem_extChartAt_source _
  have ht := left_mem_Icc.mpr d.length.le
  obtain ⟨g,he,hg,h₃⟩ := metric_germ_six p
  have hg' : MetricAt g (extChartAt I8 p (σ 0)) := by rw [h₀]; exact hg
  have h₃' : ContDiffAt ℝ 3 g (extChartAt I8 p (σ 0)) := by rw [h₀]; exact h₃
  have hf : 𝓝[>] (0:ℝ) ≤ 𝓝[Ioo 0 L] (0:ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT d.length))
  have hc : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 L] (0:ℝ) := hf.trans (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hh := (d.two_systems v b w h hs hn ho ht p hp he hg' h₃').filter_mono hf
  let x := extChartAt I8 p ∘ σ
  have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (x 0)) :=
    (continuousAt_extChartAt' hp).tendsto.comp ((d.unit.cont 0 ht).tendsto.mono_left hc)
  have hv : Tendsto (deriv x) (𝓝[>] (0:ℝ)) (𝓝 (alongChart I8 σ p (d.vec 0) 0)) := by
    apply ((d.parallel 0 _ ht p hp).continuousWithinAt.tendsto.mono_left hc).congr'
    filter_upwards [Ioo_mem_nhdsGT d.length,hh] with s hu hu'
    exact d.vec_velocity hu hu'.1
  have hY := h.first_variation (z:=z) hA
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT d.length)).mono ho) v
  obtain ⟨hy,hz⟩ := rate_limit (Y:=rawColumn F z p v) hg' hx hv hY.2.2
  obtain ⟨hw,hu⟩ := d.combined_cont p hp ht b w
  have hw' : d.combined p b w 0 = 0 := by simp [combined,alongChart,(d.initial w).1]
  have hw₀ := hw.tendsto.mono_left hc
  have hu₀ := hu.tendsto.mono_left hc
  rw [hw'] at hw₀
  rw [hR] at hu₀
  exact d.eq_chart v b w ho hd ht p hp
    (JacobiSystem.right_unique hg' hx hv hy hz hw₀ hu₀
      (hh.mono fun _ h' => h'.2.1) (hh.mono fun _ h' => h'.2.2)) d.length

end ChordJacobi
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM4 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 8) p} {z : Space 8}
    (d : ChordJacobi (beam F z) L)
    {B : Space 8 → Space 8}
local notation "σ" => beam F z
variable (v : Space 8) (b : ℝ) (w : Coeff 7)

theorem along_equal (h : Seed I8 F B) (hs : ShortCharts ((I8).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I8 (σ s) ∘ F.F) (s • z))
    (ht : t ∈ Ioo 0 L) (hL : ∀ᶠ s in 𝓝[<] t, d.agreesAt v b w s) :
    d.agreesAt v b w t ∧ ∀ᶠ s in 𝓝[>] t, d.agreesAt v b w s := by
  let q := σ t
  have hq : σ t ∈ (extChartAt I8 q).source := mem_extChartAt_source _
  obtain ⟨g,he,hg,h₃⟩ := metric_germ_six q
  have ht' := Ioo_subset_Icc_self ht
  have hh := d.two_systems v b w h hs hn ho ht' q hq he hg h₃
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at hh
  have hx := (segment_geodesic d.unit ht d.inside).2.2.2
  have hv : ContinuousAt (deriv (extChartAt I8 q ∘ σ)) t :=
    (hx.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  have h₁ : rawColumn F z q v =ᶠ[𝓝[<] t] d.combined q b w := by
    filter_upwards [hL,hh.filter_mono nhdsWithin_le_nhds] with s hs' hm
    exact hs' q hm.1
  obtain ⟨h₂,h₄⟩ := JacobiSystem.continue_right hg hx.continuousAt hv
    (hh.mono fun _ h' => h'.2.1) (hh.mono fun _ h' => h'.2.2) h₁
  exact ⟨d.switch_column v b w hq (ho t ht) (hd t ht) h₂,
    d.eq_chart v b w ho hd ht' q hq h₄ ht.2⟩

end ChordJacobi
end BoundaryArea.Eight
end
end

/-! ## GenuineEndpoint -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从极点的微分恢复整条开弦的变分公式，接入真实出口和八维面积比较。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance comparisonTwoX1 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

variable (L : Space 8 ≃L[ℝ] Space 8)
theorem start_rate {B : Space 8 → Space 8}
    (hs : Seed I8 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0)
    (hi : ∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (a : Space 8) :
    (J₀).combinedRate (p:M) (inner ℝ a (u:Space 8)) (initialCoord hc c p u h L a) 0 =
      L a := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I8 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 8) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I8 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 8)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  let d := J₀
  let C := firstAxes hc c p u h
  let v := startVector p L a
  have ho := first_orth hc c p u h
  have he : ∑ i : Fin 8, inner ℝ v (C i) • C i = v := by
    apply frame_ext ho (Height.tangent_dim I8 (p:M))
    intro j
    rw [sum_inner]
    simp [C,real_inner_smul_left,orthonormal_iff_ite.mp ho]
  have ha : inner ℝ v (C 0) = inner ℝ a (u:Space 8) := by rw [show C 0 = _ from hr,hv]
  have hw (i : Fin 8) : coframe I8 (p:M) (C i) =
      alongChart I8 (fun s : ℝ => (A₀).F (s • (u:Space 8))) (p:M) (d.vec i) 0 :=
    atPoint_components (γ:=fun s : ℝ => (A₀).F (s • (u:Space 8))) (t:=0) (at_origin hc c p u) (d.vec i)
  have hc' := congrArg (coframe I8 (p:M)) he
  rw [Fin.sum_univ_succ,ha,map_add,map_smul,hw,map_sum] at hc'
  simp only [map_smul,hw] at hc'
  have he' : coframe I8 (p:M) v = L a := (coframe I8 (p:M)).apply_symm_apply _
  rw [he'] at hc'
  unfold ChordJacobi.combinedRate
  simp only [alongChart,((J₀).initial (initialCoord hc c p u h L a)).2,ChordFrame.lift,map_sum,map_smul]
  exact hc'

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance comparisonTwoX2 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

/-- 开弦角向微分无需附加任何变分假设。 -/
theorem genuine_beam : BeamLaw hc c p u h := by
  intro B L hs hd hi s ht q hq a
  let F := (A₀).toFlow
  let d : ChordJacobi (beam F (u:Space 8)) ℓ₀ := J₀
  let w := initialCoord hc c p u h L a
  let b := inner ℝ a (u:Space 8)
  have hn : (u:Space 8) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hz : ℓ₀ • (u:Space 8) ∈ F.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  have ho : ∀ t ∈ Ioo 0 ℓ₀, F.D ∈ 𝓝 (t • (u:Space 8)) :=
    fun _ h' => domain_open hc c p u h h'
  have hf : ∀ t ∈ Ioo 0 ℓ₀, DifferentiableAt ℝ
      (extChartAt I8 (beam F (u:Space 8) t) ∘ F.F) (t • (u:Space 8)) := by
    intro t hu
    obtain ⟨hm,hy⟩ := beam_inside (A:=A₀) (θ:=u) (wall_short hc) d.length hz hu
    exact ((polarAt_full hc c p).center hm hy).1.hasFDerivAt.differentiableAt
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), d.agreesAt a b w t :=
    d.first_equal a b w hs (wall_short hc) hn ho hf hd (start_rate hc c p u h L hs hd hi a)
  have hA : ∀ t ∈ Ioo 0 ℓ₀, d.agreesAt a b w t :=
    interval_forward h₀ (fun _ ht' => d.along_equal a b w hs (wall_short hc) hn ho hf ht')
  exact hA s ht q hq

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance comparisonTwoX3 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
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

/-- 在正则射线上两条等式同时成立。D 使用实际出口微分，时间以弧长标定。 -/
theorem endpoint_identities :
    let D := projectedD hc c p u h (polarAt_origin hc c p)
    let T := transverse (finalAxes hc c p u h) (terminalBasis (X₀ u))
    T * D = (J₀).v.J ℓ₀ ∧ |D.det| = |(D₀ p u).det| :=
  ⟨true_projection hc c p u h (genuine_beam hc c p u h),true_volume hc c p u h⟩

def geometricLink : EndpointLink hc c p u h :=
  actualLinks hc c p (genuine_beam hc c p) u h

theorem flat_pull : FlatPull hc c p :=
  recovers_flat hc c p (fun v hv => of_beam hc c p v hv (genuine_beam hc c p v hv))
    (polarAt_origin hc c p)

end ExitCoordinates
end BoundaryArea.Eight
end
end
