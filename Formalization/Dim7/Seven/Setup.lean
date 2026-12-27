import BoundaryArea.Action
import BoundaryArea.AlignFrame
import BoundaryArea.Bending
import BoundaryArea.ChangeOfArea
import BoundaryArea.ChartImage
import BoundaryArea.ChartLipschitz
import BoundaryArea.ChartMetric
import BoundaryArea.ChartWeights
import BoundaryArea.Column
import BoundaryArea.Components
import BoundaryArea.CovariantPath
import BoundaryArea.CurvatureForm
import BoundaryArea.DirectionJet
import BoundaryArea.DiskMap
import BoundaryArea.DiskStay
import BoundaryArea.ExpPolar
import BoundaryArea.Forms
import BoundaryArea.GeoDependence
import BoundaryArea.GeoSpray
import BoundaryArea.InteriorChart
import BoundaryArea.InverseWeight
import BoundaryArea.Koszul
import BoundaryArea.LaunchMatrix
import BoundaryArea.LinearIVP
import BoundaryArea.LocalBounds
import BoundaryArea.LocalVariation
import BoundaryArea.LogGradient
import BoundaryArea.LogLinear
import BoundaryArea.NormalCoordinates
import BoundaryArea.NormalData
import BoundaryArea.NormalDisk
import BoundaryArea.OnePole
import BoundaryArea.Parametrization
import BoundaryArea.PicardLocal
import BoundaryArea.Polar
import BoundaryArea.PropagateEq
import BoundaryArea.PullCurvature
import BoundaryArea.PushColumn
import BoundaryArea.Reciprocal
import BoundaryArea.Scale
import BoundaryArea.Semiconcave
import BoundaryArea.Shortest
import BoundaryArea.Slices
import BoundaryArea.SoftNorm
import BoundaryArea.StrictVolume
import BoundaryArea.TensorSymmetry
import BoundaryArea.Trajectories
import BoundaryArea.Translation
import BoundaryArea.TransverseExpand
import BoundaryArea.UnitSegment
import BoundaryArea.UnitTangent
import BoundaryArea.VelocityHeight
import BoundaryArea.WallMetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian


/-! ## Shot -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

abbrev Dir := UnitDir (Space 7)
def half {S : Type*} [MetricSpace S] (y : S × S) := dist y.1 y.2 / 2

namespace Shot
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem length_eq (p x : I.boundary M) : 2*half (p,x) = dist (p:M) (x:M) := by
  change 2*(dist (p:M) (x:M) / 2) = _
  ring

end Shot
end BoundaryArea.Seven
end
end

/-! ## Ricci -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 以切空间上的径向曲率算子 R(·,u)u 描述 Ricci 符号。
后面的 ofMetric 从度量构造 R。径向分量为零，故横向迹等于全迹。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

structure Curvature (I : ModelWithCorners ℝ (Space 7) H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] where
  R : ∀ z : M, TangentSpace I z → TangentSpace I z →ₗ[ℝ] TangentSpace I z
  radial : ∀ z u, R z u u = 0

def Curvature.nonnegative (R : Curvature I M) : Prop :=
  ∀ z : M, ∀ u : TangentSpace I z, ∀ e : Fin 7 → TangentSpace I z, Orthonormal ℝ e →
    0 ≤ ∑ i, inner ℝ (R.R z u (e i)) (e i)

def Curvature.represents (R : Curvature I M) (z : M) (K : Mat 6) : Prop :=
  ∃ e : Fin 7 → TangentSpace I z, Orthonormal ℝ e ∧
    ∀ i j : Fin 6, K i j = inner ℝ (R.R z (e 0) (e j.succ)) (e i.succ)

theorem Curvature.trace {R : Curvature I M} (h : R.nonnegative) {z : M} {K : Mat 6}
    (hr : R.represents z K) : 0 ≤ K.trace := by
  obtain ⟨e,he,hk⟩ := hr
  have ht := h z (e 0) e he
  rw [Fin.sum_univ_succ,R.radial,inner_zero_left,zero_add] at ht
  simpa only [Matrix.trace,Matrix.diag_apply,hk] using ht
end BoundaryArea.Seven
end
end

/-! ## TangentMetric -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 直接从 Mathlib 切丛的黎曼内积取出首选坐标图中的度量。
I 的像可以有边界。切向量由同一张图的切丛平凡化表示。 -/
noncomputable section
open Manifold Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

abbrev trivAt (p : M) := trivializationAt E (fun x : M => TangentSpace I x) p

def coframe (p : M) : TangentSpace I p ≃L[ℝ] E :=
  (trivAt I p).continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt _ _ _)

def liftAt (p y : M) : E →L[ℝ] TangentSpace I y := (trivAt I p).symmL ℝ y

theorem lift_coframe (p : M) (v : TangentSpace I p) :
    liftAt I p p (coframe I p v) = v :=
  (coframe I p).symm_apply_apply v

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

def metricAtPoint (p y : M) : Form E :=
  let L := liftAt I p y
  let G : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := innerSL ℝ
  (L.precomp ℝ).comp (G.comp L)

theorem metricAtPoint_apply (p y : M) (u v : E) :
    metricAtPoint I p y u v = inner ℝ (liftAt I p y u) (liftAt I p y v) := rfl

def metricIn (p : M) (z : E) := metricAtPoint I p ((extChartAt I p).symm z)

theorem metric_center (p : M) (u v : TangentSpace I p) :
    metricIn I p (extChartAt I p p) (coframe I p u) (coframe I p v) = inner ℝ u v := by
  rw [metricIn,(extChartAt I p).left_inv (mem_extChartAt_source p),
    metricAtPoint_apply,lift_coframe,lift_coframe]

theorem metric_positive {p y : M} (hy : y ∈ (trivAt I p).baseSet) :
    Positive (metricAtPoint I p y) := by
  constructor
  · intro u v
    rw [metricAtPoint_apply,metricAtPoint_apply]
    exact real_inner_comm _ _
  · intro v hv
    have hn : liftAt I p y v ≠ 0 := by
      intro hz
      have he := (trivAt I p).continuousLinearMapAt_symmL (R:=ℝ) hy v
      change (trivAt I p).continuousLinearMapAt ℝ y (liftAt I p y v) = v at he
      rw [hz,map_zero] at he
      exact hv he.symm
    rw [metricAtPoint_apply,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)

theorem positive_in (p : M) :
    ∀ᶠ z in 𝓝[range I] (extChartAt I p p), Positive (metricIn I p z) := by
  have ht : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range (I:=I) p).le
  have hu : (trivAt I p).baseSet ∈ 𝓝 p := (trivAt I p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu)] with z hz
  exact metric_positive I hz

end BoundaryArea.LC
end
end

/-! ## BundleSmooth -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 切丛度量的光滑性在模型的相对邻域内成立，包括边界处。 -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open Manifold Bundle Filter Topology Set ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [hmetric : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem metricIn_smooth (p : M) :
    ContDiffWithinAt ℝ 2 (metricIn I p) (range I) (extChartAt I p p) := by
  obtain ⟨g,hg,h⟩ := hmetric.exists_contMDiff
  have hs := hg p
  rw [contMDiffAt_section] at hs
  have ht : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p) p := by
    apply hs.congr_of_eventuallyEq
    have hu : (trivAt I p).baseSet ∈ 𝓝 p := (trivAt I p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    filter_upwards [hu] with y hy
    ext u v
    rw [metricAtPoint_apply,h,hom_trivializationAt_apply]
    have h₃ : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by simp
    rw [inCoordinates_apply_eq₂ hy hy h₃]
    simp [liftAt,trivAt]
  exact (contMDiffAt_iff.mp ht).2

end BoundaryArea.LC
end
end

/-! ## Scan -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Angle
abbrev surface (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S] := (μH[((6:ℕ):ℝ)] : Measure S)

def jacWeight (D : Dir → Mat 6) (u : Dir) := ENNReal.ofReal |(D u).det|
end BoundaryArea.Seven
end
end

/-! ## PolarEquality -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
theorem dim_seven : Fact (Module.finrank ℝ (Space 7) = 6+1) := ⟨by simp [Space]⟩

theorem angle_positive (c : Dir) : 0 < 2*(directions 6 c).real univ := by
  haveI := dim_seven
  haveI := dir_finite (m:=6) c
  have h := dir_support (m:=6) c (c:Space 7) (Angle.unit c)
    (by rw [Angle.self]; norm_num) 1 zero_lt_one
  have hn : 0 < directions 6 c univ := lt_of_lt_of_le h (measure_mono (subset_univ _))
  exact mul_pos (by norm_num) (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _))

theorem total_area (I : ModelWithCorners ℝ (Space 7) H) (M : Type*) [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] :
    (surface (I.boundary M)).real univ = (μH[(6:ℝ)] (I.interior M)ᶜ).toReal := by
  simpa [Measure.real_def,surface] using congrArg ENNReal.toReal (boundary_area (Y:=M) I 6)

end BoundaryArea.Seven
end
end

/-! ## BoundaryTensor -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 边界每点的实际切空间。在给定单位法向的正交补上表达第二基本形式。
法向场选取、第二基本形式的几何构造仍独立于本节。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Submodule
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

abbrev PlaneAt (x : I.boundary M) (ν : TangentSpace I (x:M)) := (ℝ ∙ ν)ᗮ

structure Tensor (I : ModelWithCorners ℝ (Space 7) H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] where
  ν : ∀ x : I.boundary M, TangentSpace I (x:M)
  unit : ∀ x, ‖ν x‖ = 1
  C : ∀ x, PlaneAt x (ν x) →ₗ[ℝ] PlaneAt x (ν x) →ₗ[ℝ] ℝ
  symm : ∀ x u v, C x u v = C x v u
  frame : ∀ x, Fin 6 → PlaneAt x (ν x)
  orth : ∀ x, Orthonormal ℝ (frame x)

namespace Tensor
variable (T : Tensor I M)

def matrix (x : I.boundary M) := entries (T.C x) (T.frame x)

def lower (k : ℝ) : Prop := ∀ x u, k * ‖u‖^2 ≤ T.C x u u

theorem normalized {k : ℝ} (hk : 0 < k) (h : T.lower k) (x : I.boundary M) :
    ConvexForm (k⁻¹ • T.matrix x) :=
  convex_of_lower _ _ hk (T.orth x) (T.symm x) (h x)

theorem convex (h : T.lower 1) (x : I.boundary M) : ConvexForm (T.matrix x) := by
  simpa using T.normalized zero_lt_one h x

end Tensor
end BoundaryArea.Seven
end
end

/-! ## Collar -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! # 第二基本形式下界给出边界屏障
D 与 H 分别是内正定义函数的方向导数与协变 Hessian。
中心处只对切向量使用 H = -C。以单位球紧性得到邻域中的严格不等式。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Submodule
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
variable {T : Tensor I M} {p : I.boundary M}

structure Defining (T : Tensor I M) (p : I.boundary M) where
  D : Space 7 → Space 7 → ℝ
  Hρ : Space 7 → Space 7 → ℝ
  frame : Space 7 ≃ₗᵢ[ℝ] TangentSpace I (p:M)
  dCont : Continuous (fun z : Space 7 × Space 7 => D z.1 z.2)
  hCont : Continuous (fun z : Space 7 × Space 7 => Hρ z.1 z.2)
  normal : ∀ v, D 0 v = -inner ℝ (frame v) (T.ν p)
  shape : ∀ v, ∀ hv : frame v ∈ PlaneAt p (T.ν p),
    Hρ 0 v = -T.C p ⟨frame v,hv⟩ ⟨frame v,hv⟩

namespace Defining
variable (b : Defining T p)

theorem uniform (hc : T.lower 1) :
    ∃ U ∈ 𝓝 (0:Space 7), ∀ z ∈ U, ∀ v : Space 7, ‖v‖ = 1 →
      b.D z v = 0 → b.Hρ z v < 0 := by
  let N := {y : Space 7 × Space 7 | b.D y.1 y.2 ≠ 0} ∪
    {y : Space 7 × Space 7 | b.Hρ y.1 y.2 < 0}
  have ho : IsOpen N := (isOpen_ne_fun b.dCont continuous_const).union
    (isOpen_lt b.hCont continuous_const)
  have hs : {(0:Space 7)} ×ˢ sphere (0:Space 7) 1 ⊆ N := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    change z = 0 at hz
    subst z
    rw [mem_sphere,dist_zero_right] at hv
    by_cases hd : b.D 0 v = 0
    · have he : b.frame v ∈ PlaneAt p (T.ν p) := by
        rw [b.normal,neg_eq_zero] at hd
        exact mem_orthogonal_singleton_iff_inner_left.mpr hd
      right
      change b.Hρ 0 v < 0
      rw [b.shape v he,neg_lt_zero]
      apply lt_of_lt_of_le _ (hc p _)
      change 0 < 1*‖b.frame v‖^2
      rw [b.frame.norm_map,hv]
      norm_num
    · exact Or.inl hd
  obtain ⟨U,V,hu,_,h₁,h₂,hh⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hs
  refine ⟨U,hu.mem_nhds (h₁ (mem_singleton _)),?_⟩
  intro z hz v hv hd
  have h := hh (show (z,v) ∈ U ×ˢ V from ⟨hz,h₂ (by rwa [mem_sphere,dist_zero_right])⟩)
  exact (show b.D z v ≠ 0 ∨ b.Hρ z v < 0 from h).resolve_left (fun hn => hn hd)

def Along (U : Set (Space 7)) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ 0 ≤ f 0 ∧ 0 ≤ f 1 ∧
  ∀ s ∈ Ioo (0:ℝ) 1, ∃ z ∈ U, ∃ v : Space 7, ‖v‖ = 1 ∧ ∃ L > 0,
    (∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t) ∧
    HasDerivAt f (L*b.D z v) s ∧ HasDerivAt (deriv f) (L^2*b.Hρ z v) s

def Extension : Prop :=
  ∀ U ∈ 𝓝 (0:Space 7), ∃ V ∈ 𝓝 (p:M), ∃ δ : M → M → ℝ,
    (∀ a ∈ V, ∀ x ∈ V, δ a x ≤ dist a x) ∧
    ∀ a ∈ V, ∀ x ∈ V, a ≠ x → ∃ f : ℝ → ℝ, b.Along U f ∧
      ((∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) → dist a x ≤ δ a x) ∧
      (a ≠ p → x ≠ p → δ a p + δ p x ≤ δ a x → ∃ t ∈ Ioo (0:ℝ) 1, f t = 0)

end Defining

theorem short_of_extension (hc : T.lower 1)
    (he : ∀ p, ∃ b : Defining T p, b.Extension) : ShortCharts (I.interior M) := by
  intro p hp
  have hp' : p ∈ I.boundary M := by rwa [← ModelWithCorners.compl_interior]
  obtain ⟨b,hb⟩ := he ⟨p,hp'⟩
  obtain ⟨U,hU,hneg⟩ := b.uniform hc
  obtain ⟨V,hV,δ,hd,hg⟩ := hb U hU
  refine ⟨V,hV,δ,hd,?_⟩
  intro a ha x hx hax
  obtain ⟨f,hf,hl,ht⟩ := hg a ha x hx hax
  refine ⟨f,⟨hf.1,hf.2.1,hf.2.2.1,?_⟩,hl,ht⟩
  intro s hs _ h₀
  obtain ⟨z,hz,v,hv,L,hL,hf',h₁,h₂⟩ := hf.2.2.2 s hs
  rw [h₁.deriv] at h₀
  have hn := hneg z hz v hv ((mul_eq_zero.mp h₀).resolve_left hL.ne')
  exact ⟨hf',_,mul_neg_of_pos_of_neg (pow_pos hL 2) hn,h₂⟩

end BoundaryArea.Seven
end
end

/-! ## DenseAngle -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 在终点集的可数稠密子集上同时挑选极点。开映射把方向上的开集
送到非空开集，因而能把反向余弦的等式推广到所有有效方向。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Seven
open Radial Rigidity Intrinsic Angle

def HasChart {S : Type*} [MetricSpace S] (p : S) : Prop :=
  ∃ Q : S → Space 6, MetricVolume.OrthogonalChart Q p

theorem dense_angle {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [TopologicalSpace.SeparableSpace S] {μ : Measure S} [NeZero μ]
    {b : S × S → ℝ} (hg : ∀ᵐ x ∂μ, HasChart x)
    (hb : ∀ p, HasChart p → ∀ᵐ x ∂μ, half (p,x) = b (p,x)) :
    ∃ p, HasChart p ∧ ∃ T : Set S, Dense T ∧ ∀ x ∈ T, HasChart x → half (p,x) = b (x,p) := by
  obtain ⟨T,hT,hd⟩ := TopologicalSpace.exists_countable_dense S
  have h : ∀ᵐ p ∂μ, ∀ x ∈ T, HasChart x → half (x,p) = b (x,p) := by
    apply (ae_ball_iff hT).mpr
    intro x _
    by_cases hc : HasChart x
    · exact (hb x hc).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ h => False.elim (hc h)
  obtain ⟨p,hc,hp⟩ := (hg.and h).exists
  refine ⟨p,hc,T,hd,fun x hx hq => ?_⟩
  rw [← hp x hx hq]
  simp only [half,dist_comm p x]

end BoundaryArea.Seven
end
end

/-! ## MetricOperator -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 只使用给定的黎曼内积和模型图计算径向算子。导数沿模型像计算，
在内点化为通常 Fréchet 导数。不把不同图之间的相容性当成已证明的结论。 -/
noncomputable section
open Manifold Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gammaOn (g : E → Form E) (S : Set E) (x : E) : Symbols E :=
  symbols (g x) (fderivWithin ℝ g S x)

def curvatureOn (g : E → Form E) (S : Set E) (x : E) : Three E :=
  curvatureForm (gammaOn g S x) (fderivWithin ℝ (gammaOn g S) S x)

def radialOn (g : E → Form E) (S : Set E) (x v : E) : E →L[ℝ] E :=
  ((curvatureOn g S x).flip v).flip v

theorem radialOn_apply (g : E → Form E) (S : Set E) (x v u : E) :
    radialOn g S x v u = curvatureOn g S x u v v := rfl

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def operator (p : M) (v : TangentSpace I p) : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  let e := coframe I p
  let L := radialOn (metricIn I p) (range I) (extChartAt I p p) (e v)
  (liftAt I p p).toLinearMap.comp (L.toLinearMap.comp e.toLinearEquiv.toLinearMap)

theorem operator_eq (p : M) (v u : TangentSpace I p) :
    operator I p v u = liftAt I p p
      (curvatureOn (metricIn I p) (range I) (extChartAt I p p)
        (coframe I p u) (coframe I p v) (coframe I p v)) := rfl

theorem radial_zero (p : M) (v : TangentSpace I p) : operator I p v v = 0 := by
  rw [operator_eq,curvatureOn,equal_slots,map_zero]

end BoundaryArea.LC

namespace BoundaryArea.Seven
open Intrinsic LC Rigidity
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Space 7) H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def ofMetric : Curvature I M where
  R := operator I
  radial := radial_zero I

def RicciSign : Prop := (ofMetric I M).nonnegative
end BoundaryArea.Seven
end
end

/-! ## RelativeMetric -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 带边图中的相对导数及其连续性。 -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
open ContinuousLinearMap Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem smooth_bilinearWithin {F G W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E → F} {b : E → G}
    (ha : ContDiffWithinAt ℝ 1 a S x) (hb : ContDiffWithinAt ℝ 1 b S x) (q : F → G → W)
    (hu : ∀ f g d, q (f+g) d = q f d + q g d)
    (hs : ∀ (r : ℝ) f d, q (r • f) d = r • q f d)
    (hv : ∀ f d e, q f (d+e) = q f d + q f e)
    (ht : ∀ f (r : ℝ) d, q f (r • d) = r • q f d) :
    ContDiffWithinAt ℝ 1 (fun y => q (a y) (b y)) S x := by
  let T (f : F) : G →ₗ[ℝ] W := { toFun := q f, map_add' := hv f, map_smul' := ht f }
  let L : F →ₗ[ℝ] G →L[ℝ] W :=
    { toFun := fun f => (T f).toContinuousLinearMap
      map_add' := by intro f g; ext d; exact hu f g d
      map_smul' := by intro r f; ext d; exact hs r f d }
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffWithinAt ha).clm_apply hb

variable [FiniteDimensional ℝ E]

theorem regularOn (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) :
    ContDiffWithinAt ℝ 1 (gammaOn g S) S x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := p.equiv
  have ha : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hb : ContDiffWithinAt ℝ 1 (fun y => ContinuousLinearMap.inverse (g y)) S x :=
    ha.comp_contDiffWithinAt x (h.of_le (by norm_num))
  have hd := h.fderivWithin_right (m:=1) hu (by norm_num) hx
  apply smooth_bilinearWithin (W:=Symbols E) hb hd (fun D d => (D.postcomp E).comp (low d))
  · intro D K d; ext u v; rfl
  · intro r D d; ext u v; rfl
  · intro D d e
    have he : low (d+e) = low d + low e := by
      ext u v w
      simp only [low_eq,add_apply]
      ring
    ext u v
    change D (low (d+e) u v) = D (low d u v) + D (low e u v)
    rw [he,add_apply,add_apply,map_add]
  · intro D r d
    have he : low (r • d) = r • low d := by
      ext u v w
      change low (r • d) u v w = r * low d u v w
      rw [low_eq,low_eq]
      change (1/2:ℝ)*(r*d u v w + r*d v u w - r*d w u v) = _
      ring
    ext u v
    change D (low (r • d) u v) = r • D (low d u v)
    rw [he,← map_smul]; rfl

theorem continuous_curvatureOn (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (u v w : E) :
    ContinuousWithinAt (fun y => curvatureOn g S y u v w) S x := by
  have ht := regularOn h p hu hx
  have ha := ht.continuousWithinAt
  have hb := (ht.fderivWithin_right (m:=0) hu (by simp) hx).continuousWithinAt
  simp only [curvatureOn,curvature_eq]
  have ha' (a b : E) := (ha.clm_apply (continuousWithinAt_const (b:=a))).clm_apply
    (continuousWithinAt_const (b:=b))
  have hb' (a b : E) := ((hb.clm_apply (continuousWithinAt_const (b:=a))).clm_apply
    (continuousWithinAt_const (b:=b))).clm_apply (continuousWithinAt_const (b:=w))
  exact ((hb' u v).add ((ha.clm_apply continuousWithinAt_const).clm_apply (ha' v w))).sub
    ((hb' v u).add ((ha.clm_apply continuousWithinAt_const).clm_apply (ha' u w)))

end BoundaryArea.LC
end
end

/-! ## MetricInterior -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 图中心为内点时，从切丛的黎曼度量得到局部测地线方程的解。 -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem gammaOn_eq (hn : S ∈ 𝓝 x) :
    gammaOn g S x = gamma g x := by
  exact congrArg (symbols (g x)) (fderivWithin_of_mem_nhds (𝕜:=ℝ) (f:=g) hn)

theorem curvatureOn_eq (hn : S ∈ 𝓝 x) :
    curvatureOn g S x = curvatureForm (gamma g x) (fderiv ℝ (gamma g) x) := by
  have he : gammaOn g S =ᶠ[𝓝 x] gamma g := by
    filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr hn)] with y hy
    exact gammaOn_eq (eventually_mem_set.mp hy)
  rw [curvatureOn,gammaOn_eq hn]
  exact congrArg (curvatureForm (gamma g x))
    ((fderivWithin_of_mem_nhds (𝕜:=ℝ) (f:=gammaOn g S) hn).trans he.fderiv_eq)

theorem metricAt_interior (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hn : S ∈ 𝓝 x) : MetricAt g x := by
  rw [nhdsWithin_eq_nhds.mpr hn] at hp
  exact ⟨h.contDiffAt hn,hp⟩

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem interiorMetric {p : M} (hp : p ∈ I.interior M) :
    MetricAt (metricIn I p) (extChartAt I p p) :=
  metricAt_interior (metricIn_smooth I p) (positive_in I p) (mem_interior_iff_mem_nhds.mp hp)

variable [FiniteDimensional ℝ E]

theorem local_geodesic {p : M} (hp : p ∈ I.interior M) (w : TangentSpace I p) :
    ∃ c v : ℝ → E, c 0 = extChartAt I p p ∧ v 0 = coframe I p w ∧
      ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε,
        GeodesicAt (metricIn I p) c v t ∧ MetricAt (metricIn I p) (c t) ∧
        c t ∈ (extChartAt I p).target := by
  obtain ⟨c,v,hc,hv,ε,hε,hs⟩ := (interiorMetric I hp).geodesic (coframe I p w)
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε,hε⟩
  have ht : Tendsto c (𝓝 0) (𝓝 (extChartAt I p p)) := by
    rw [← hc]; exact (hs 0 h₀).1.1.continuousAt.tendsto
  have hm : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
    rw [← nhdsWithin_eq_nhds.mpr hn]
    exact extChartAt_target_mem_nhdsWithin p
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (Ioo_mem_nhds h₀.1 h₀.2)).and (ht.eventually (eventually_mem_set.mpr hm)))
  refine ⟨c,v,hc,hv,δ,hδ,?_⟩
  intro t h
  obtain ⟨ha,hb⟩ := hd t (by simpa [Real.ball_eq_Ioo] using h)
  exact ⟨(hs t ha).1,(hs t ha).2,hb⟩

end BoundaryArea.LC
end
end

/-! ## ChartRegular -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 非中心点处的图中度量。使用任意包含该点的首选切丛平凡化。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
open Manifold Bundle Filter Topology Set ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [hmetric : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p x : M}

theorem smooth_on_chart (hp : x ∈ (extChartAt I p).source) :
    ContDiffWithinAt ℝ 2 (metricIn I p) (range I) (extChartAt I p x) := by
  haveI : IsManifold I (2+1) M := (inferInstance : IsManifold I 3 M)
  haveI : ContMDiffVectorBundle 2 E (fun y : M => TangentSpace I y) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨g,hg,h⟩ := hmetric.exists_contMDiff
  let τ := trivializationAt (Form E) (fun z : M =>
    TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) p
  have hx : x ∈ (trivAt I p).baseSet := by
    change x ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have hx' : x ∈ τ.baseSet := by
    have hu : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
    simp [τ,Form,hu]
  have hs := (τ.contMDiffAt_section_iff (IB:=I) (n:=2) hx').mp (hg x)
  have ht : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p) x := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [(trivAt I p).open_baseSet.mem_nhds hx] with y hy
    ext u v
    unfold τ
    rw [metricAtPoint_apply,h,hom_trivializationAt_apply]
    have h₃ : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by simp
    rw [inCoordinates_apply_eq₂ hy hy h₃]
    simp [liftAt,trivAt]
  have hc := contMDiffWithinAt_extChartAt_symm_range (n:=2) p ((extChartAt I p).map_source hp)
  have ha : ContMDiffAt I 𝓘(ℝ,Form E) 2 (metricAtPoint I p)
      ((extChartAt I p).symm (extChartAt I p x)) := by rwa [(extChartAt I p).left_inv hp]
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (ha.comp_contMDiffWithinAt _ hc)

omit hmetric in
theorem positive_on_chart (hp : x ∈ (extChartAt I p).source) :
    ∀ᶠ y in 𝓝[range I] (extChartAt I p x), Positive (metricIn I p y) := by
  have ht : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  have hu : (trivAt I p).baseSet ∈ 𝓝 x := by
    change (chartAt H p).source ∈ 𝓝 x
    rw [← extChartAt_source I]
    exact extChartAt_source_mem_nhds' hp
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu)] with z hz
  exact metric_positive I hz

theorem metric_on_chart (hp : x ∈ (extChartAt I p).source)
    (hi : extChartAt I p x ∈ interior (range I)) :
    MetricAt (metricIn I p) (extChartAt I p x) :=
  metricAt_interior (smooth_on_chart hp) (positive_on_chart hp) (mem_interior_iff_mem_nhds.mp hi)

end BoundaryArea.LC
end
end

/-! ## BoundarySymmetry -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 模型像内部稠密，径向自伴性通过相对连续性传到边界。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem radial_sym_on (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : x ∈ closure (interior S)) (u v w : E) :
    g x (curvatureOn g S x u v v) w = g x (curvatureOn g S x w v v) u := by
  haveI : (𝓝[interior S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hd
  have hc (a b : E) : ContinuousWithinAt (fun y => g y (curvatureOn g S y a v v) b)
      (interior S) x :=
    ((h.continuousWithinAt.clm_apply
      (continuous_curvatureOn h (hp.self_of_nhdsWithin hx) hu hx a v v)).clm_apply
      continuousWithinAt_const).mono interior_subset
  apply tendsto_nhds_unique_of_eventuallyEq (hc u w) (hc w u)
  have h₁ := h.eventually (by simp)
  rw [insert_eq_of_mem hx] at h₁
  have h₂ : ∀ᶠ y in 𝓝[S] x, ∀ᶠ z in 𝓝[S] y, Positive (g z) :=
    eventually_eventually_nhdsWithin.mpr hp
  have hm : 𝓝[interior S] x ≤ 𝓝[S] x := nhdsWithin_mono _ interior_subset
  filter_upwards [h₁.filter_mono hm,h₂.filter_mono hm,self_mem_nhdsWithin]
    with y hy hpy hiy
  have hn : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hiy
  rw [curvatureOn_eq hn]
  exact (metricAt_interior hy hpy hn).radial_sym u v w

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem operator_sym (p : M) (u v w : TangentSpace I p) :
    inner ℝ (operator I p v u) w = inner ℝ (operator I p v w) u := by
  have hp : extChartAt I p p ∈ range I := mem_range_self _
  have hs := radial_sym_on (metricIn_smooth I p) (positive_in I p) I.uniqueDiffOn hp
    (I.range_subset_closure_interior hp) (coframe I p u) (coframe I p v) (coframe I p w)
  unfold metricIn at hs
  rw [(extChartAt I p).left_inv (mem_extChartAt_source p),metricAtPoint_apply,
    metricAtPoint_apply,lift_coframe,lift_coframe] at hs
  exact hs

end BoundaryArea.LC

namespace BoundaryArea.Seven
open Intrinsic LC Radial
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)]

theorem matrix_sym {p : M} {K : Mat 6} (hk : (ofMetric I M).represents p K) :
    K.transpose = K := by
  obtain ⟨e,_,he⟩ := hk
  ext i j
  rw [Matrix.transpose_apply,he,he]
  exact operator_sym I p _ _ _

end BoundaryArea.Seven
end
end

/-! ## HeightNormal -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 半空间模型的外法向。高度函数向内为正，故取其度量梯度的负方向。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology InnerProductSpace Submodule
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem symmetric_on (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : x ∈ closure (interior S)) (u v : E) :
    gammaOn g S x u v = gammaOn g S x v u := by
  haveI : (𝓝[interior S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hd
  have ha := (regularOn h (hp.self_of_nhdsWithin hx) hu hx).continuousWithinAt
  have hc (a b : E) : ContinuousWithinAt (fun y => gammaOn g S y a b) (interior S) x :=
    ((ha.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const).mono interior_subset
  apply tendsto_nhds_unique_of_eventuallyEq (hc u v) (hc v u)
  have h₁ := h.eventually (by simp)
  rw [insert_eq_of_mem hx] at h₁
  have h₂ : ∀ᶠ y in 𝓝[S] x, ∀ᶠ z in 𝓝[S] y, Positive (g z) :=
    eventually_eventually_nhdsWithin.mpr hp
  have hm : 𝓝[interior S] x ≤ 𝓝[S] x := nhdsWithin_mono _ interior_subset
  filter_upwards [h₁.filter_mono hm,h₂.filter_mono hm,self_mem_nhdsWithin]
    with y hy hpy hiy
  have hn : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hiy
  rw [gammaOn_eq hn]
  exact (metricAt_interior hy hpy hn).symm u v

end BoundaryArea.LC

namespace BoundaryArea.Seven
open Intrinsic LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

structure Height (I : ModelWithCorners ℝ (Space 7) H) where
  h : Space 7 →L[ℝ] ℝ
  nonzero : h ≠ 0
  model : range I = {x | 0 ≤ h x}

namespace Height
variable (b : Height I) (p : M)

theorem tangent_dim (I : ModelWithCorners ℝ (Space 7) H)
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)] (y : M) :
    Module.finrank ℝ (TangentSpace I y) = 6 + 1 := by
  rw [(coframe I y).toLinearEquiv.finrank_eq]
  simp [Space]

def raw (b : Height I) (p : M) : TangentSpace I p :=
  (coframe I p).symm (ContinuousLinearMap.inverse (metricIn I p (extChartAt I p p)) (-b.h))

theorem raw_inner (v : TangentSpace I p) :
    inner ℝ (b.raw p) v = -b.h (coframe I p v) := by
  have h₀ : extChartAt I p p ∈ range I := mem_range_self _
  obtain ⟨e,he⟩ := ((positive_in I p).self_of_nhdsWithin h₀).equiv
  rw [← metric_center I p,raw,ContinuousLinearEquiv.apply_symm_apply,he,
    ContinuousLinearMap.inverse_equiv]
  exact congrArg (fun L : Space 7 →L[ℝ] ℝ => L (coframe I p v)) (e.apply_symm_apply (-b.h))

theorem raw_ne : b.raw p ≠ 0 := by
  intro he
  apply b.nonzero
  ext u
  have hv := b.raw_inner p ((coframe I p).symm u)
  rw [he,inner_zero_left,ContinuousLinearEquiv.apply_symm_apply] at hv
  exact neg_eq_zero.mp hv.symm

def normal (b : Height I) (p : M) := ‖b.raw p‖⁻¹ • b.raw p

theorem unit : ‖b.normal p‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (b.raw_ne p))]

theorem normal_inner (v : TangentSpace I p) :
    inner ℝ (b.normal p) v = - (‖b.raw p‖⁻¹ * b.h (coframe I p v)) := by
  rw [normal,real_inner_smul_left,b.raw_inner,mul_neg]

def basis (b : Height I) (x : I.boundary M) :
    OrthonormalBasis (Fin 6) ℝ (PlaneAt x (b.normal (x:M))) :=
  haveI : Fact (Module.finrank ℝ (TangentSpace I (x:M)) = 6 + 1) := ⟨tangent_dim I (x:M)⟩
  OrthonormalBasis.fromOrthogonalSpanSingleton 6 (by
    intro h
    have hc := b.unit (x:M)
    rw [h,norm_zero] at hc
    exact zero_ne_one hc)

end Height
end BoundaryArea.Seven
end
end

/-! ## Columns -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 首选坐标图中测地线族的变分给出真正切空间中的径向矩阵。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Manifold Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.Seven
open Intrinsic LC Radial
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {p : M} {J : ℝ → Mat 6} {t : ℝ} {K : Mat 6}

theorem represents_of_column (hp : p ∈ I.interior M) {j : Fin 6}
    (h : Column (metricIn I p) (extChartAt I p p) J K t j) :
    (ofMetric I M).represents p K := by
  obtain ⟨c,e,hx,ho,_,_,_,_,hk⟩ := h
  let b : Fin 7 → Space 7 := Fin.cons (partialD timeDir c (0,t)) (fun i => e i (0,t))
  let a := fun i => (coframe I p).symm (b i)
  have he (i : Fin 7) : coframe I p (a i) = b i := (coframe I p).apply_symm_apply _
  refine ⟨a,orthonormal_iff_ite.mpr ?_,?_⟩
  · intro i l
    rw [← metric_center I p,he,he]
    exact ho i l
  · intro i l
    change K i l = inner ℝ (operator I p (a 0) (a l.succ)) (a i.succ)
    rw [← metric_center I p,operator_eq,he,he,he]
    have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
    have hb (w : Space 7) : coframe I p (liftAt I p p w) = w := (coframe I p).apply_symm_apply w
    rw [hb,curvatureOn_eq hn,hk,hx]
    simp only [sectionMatrix,tensor,b,Fin.cons_zero,Fin.cons_succ]

variable [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)]
    {L : ℝ} {r : ℝ → M}

structure Columns (I : ModelWithCorners ℝ (Space 7) H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] (r : ℝ → M) (L : ℝ) where
  length : 0 < L
  J : ℝ → Mat 6
  V : ℝ → Mat 6
  W : ℝ → Mat 6
  Z : ℝ → Mat 6
  K : ℝ → Mat 6
  dJ : ∀ s, MD J (V s) s
  dV : ∀ s, MD V (W s) s
  dW : ∀ s, MD W (Z s) s
  cZ : ∀ i j, Continuous (fun s => Z s i j)
  cK : ∀ i j, ContinuousOn (fun s => K s i j) (Icc 0 L)
  zero : J 0 = 0
  speed : V 0 = 1
  inside : ∀ t ∈ Ioo 0 L, r t ∈ I.interior M
  family : ∀ t ∈ Ioo 0 L, ∀ j : Fin 6,
    Column (metricIn I (r t)) (extChartAt I (r t) (r t)) J (K t) t j

namespace Columns
variable (d : Columns I r L)

omit [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)] in
theorem represents (ht : t ∈ Ioo 0 L) : (ofMetric I M).represents (r t) (d.K t) :=
  represents_of_column (d.inside t ht) (d.family t ht 0)

theorem symmetry (ht : t ∈ Icc 0 L) : (d.K t)ᵀ = d.K t := by
  ext i j
  have hd : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo d.length.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine tendsto_nhds_unique_of_eventuallyEq
    ((d.cK j i t ht).mono Ioo_subset_Icc_self) ((d.cK i j t ht).mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact congrFun (congrFun (matrix_sym (d.represents hs)) i) j

theorem equation (ht : t ∈ Icc 0 L) : d.W t = -(d.K t * d.J t) := by
  ext i j
  have hd : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo d.length.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  have hc : ContinuousWithinAt (fun s => -(d.K s * d.J s) i j) (Icc 0 L) t := by
    have h₀ (l : Fin 6) := (d.cK i l t ht).mul (d.dJ t l j).continuousAt.continuousWithinAt
    simp only [Matrix.mul_apply]
    have hi (S : Finset (Fin 6)) :
         ContinuousWithinAt (fun s => ∑ l ∈ S, d.K s i l * d.J s l j) (Icc 0 L) t := by
       induction S using Finset.induction_on with
       | empty => simp only [Finset.sum_empty]; exact continuousWithinAt_const
       | @insert l S hl ih =>
         simp only [Finset.sum_insert hl]
         exact (h₀ l).add ih
    exact (hi Finset.univ).neg
  refine tendsto_nhds_unique_of_eventuallyEq
    ((d.dW t i j).continuousAt.continuousWithinAt (s:=Ioo 0 L)) (hc.mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((d.family s hs j).equation (interiorMetric I (d.inside s hs)) d.dJ (d.dV s) i).1

def variation : Variation 6 L where
  J := d.J
  V := d.V
  W := d.W
  Z := d.Z
  K := d.K
  dJ := d.dJ
  dV := d.dV
  dW := d.dW
  cZ := d.cZ
  cK := d.cK
  zero := d.zero
  speed := d.speed
  ode := fun _ hs => d.equation hs
  symm := fun _ hs => d.symmetry hs

end Columns
end BoundaryArea.Seven
end
end

/-! ## HeightShape -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 标准半空间图中的第二基本形式。
h 向内为正，外法向取负梯度，C = - Hess h / |grad h| 限制在切平面上。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology Submodule ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.Seven
open Intrinsic LC Rigidity
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

namespace Height
variable (b : Height I) (x : I.boundary M)

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem zero_height : b.h (extChartAt I (x:M) (x:M)) = 0 := by
  have hp : extChartAt I (x:M) (x:M) ∈ range I := mem_range_self _
  rw [b.model] at hp
  have h₀ : 0 ≤ b.h (extChartAt I (x:M) (x:M)) := hp
  by_contra hne
  have ht : 0 < b.h (extChartAt I (x:M) (x:M)) := lt_of_le_of_ne h₀ (Ne.symm hne)
  have hi : (x:M) ∈ I.interior M := by
    change extChartAt I (x:M) (x:M) ∈ interior (range I)
    rw [b.model,mem_interior_iff_mem_nhds]
    exact (b.h.continuous.continuousAt.eventually (eventually_gt_nhds ht)).mono fun _ h => h.le
  have hm : I.boundary M ⊆ (I.interior M)ᶜ := by rw [ModelWithCorners.compl_interior]
  exact hm x.property hi

theorem tangent_iff (v : TangentSpace I (x:M)) :
    v ∈ PlaneAt x (b.normal (x:M)) ↔ b.h (coframe I (x:M) v) = 0 := by
  rw [PlaneAt,mem_orthogonal_singleton_iff_inner_right,b.normal_inner,neg_eq_zero,mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (b.raw_ne (x:M))))

def shape (b : Height I) (x : I.boundary M) :
    PlaneAt x (b.normal (x:M)) →ₗ[ℝ] PlaneAt x (b.normal (x:M)) →ₗ[ℝ] ℝ :=
  let U := (coframe I (x:M)).toLinearEquiv.toLinearMap.comp (PlaneAt x (b.normal (x:M))).subtype
  let A := gammaOn (metricIn I (x:M)) (range I) (extChartAt I (x:M) (x:M))
  LinearMap.mk₂ ℝ (fun u v => ‖b.raw (x:M)‖⁻¹ * b.h (A (U u) (U v)))
    (by intro u v w; dsimp only; rw [map_add,map_add,add_apply,map_add,mul_add])
    (by intro a u v; dsimp only; rw [map_smul,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul]; ring)
    (by intro u v w; dsimp only; rw [map_add,map_add,map_add,mul_add])
    (by intro a u v; dsimp only; rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)

theorem shape_eq (u v : PlaneAt x (b.normal (x:M))) :
    b.shape x u v = ‖b.raw (x:M)‖⁻¹ *
      b.h (gammaOn (metricIn I (x:M)) (range I) (extChartAt I (x:M) (x:M))
        (coframe I (x:M) u) (coframe I (x:M) v)) := rfl

variable [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)]

theorem shape_symm (u v : PlaneAt x (b.normal (x:M))) :
    b.shape x u v = b.shape x v u := by
  have hp : extChartAt I (x:M) (x:M) ∈ range I := mem_range_self _
  rw [shape_eq,shape_eq,symmetric_on (metricIn_smooth I (x:M)) (positive_in I (x:M))
    I.uniqueDiffOn hp (I.range_subset_closure_interior hp)]

def boundaryForm (b : Height I) (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)] :
    Tensor I M where
  ν := fun p => b.normal (p:M)
  unit := fun p => b.unit (p:M)
  C := b.shape
  symm := fun p => b.shape_symm p
  frame := fun p => b.basis p
  orth := fun p => (b.basis p).orthonormal

end Height
end BoundaryArea.Seven
end
end

/-! ## StandardSeven -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 标准带边七维流形的半空间高度函数。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology
open scoped Manifold
namespace BoundaryArea.Seven
open Intrinsic LC Rigidity

def height7 : Height (𝓡∂ 7) where
  h := EuclideanSpace.proj (0 : Fin 7)
  nonzero := by
    intro h
    have he := congrArg (fun L : Space 7 →L[ℝ] ℝ => L (EuclideanSpace.single (0:Fin 7) (1:ℝ))) h
    change EuclideanSpace.single (0:Fin 7) (1:ℝ) 0 = 0 at he
    simp [EuclideanSpace.single_apply] at he
  model := range_modelWithCornersEuclideanHalfSpace 7
end BoundaryArea.Seven
end
end

/-! ## Wall -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 七维半空间的壁面坐标与紧度量空间的有限参数覆盖。 -/
noncomputable section
open Set Filter Topology Manifold
open scoped NNReal Manifold
namespace BoundaryArea.Intrinsic

def wallL : Space 6 →ₗ[ℝ] Space 7 where
  toFun u := WithLp.toLp 2 (Fin.cons (α:=fun _ => ℝ) 0 (fun i => u i))
  map_add' := by
    intro u v
    ext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro a u
    ext i
    cases i using Fin.cases <;> simp

def wall := wallL.toContinuousLinearMap

def projectL : Space 7 →ₗ[ℝ] Space 6 where
  toFun u := WithLp.toLp 2 (fun i : Fin 6 => u i.succ)
  map_add' := by intro u v; ext i; simp
  map_smul' := by intro r u; ext i; simp

def projectWall := projectL.toContinuousLinearMap

theorem wall_zero (u : Space 6) : wall u 0 = 0 := rfl

theorem wall_range (u : Space 6) : wall u ∈ range (𝓡∂ 7) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (wall_zero u).ge

theorem wall_project {v : Space 7} (h : v 0 = 0) : wall (projectWall v) = v := by
  ext i
  cases i using Fin.cases
  · exact h.symm
  · rfl

theorem finite_patches {S : Type*} [MetricSpace S] [CompactSpace S] {m : ℕ}
    (h : ∀ x : S, ∃ (U : Set (Space m)) (j : Space m → S) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ Bornology.IsBounded U ∧ j '' U ∈ 𝓝 x) :
    ∃ n : ℕ, Nonempty (Parametrization S m (Fin n)) := by
  choose U j K hl ho hb hn using h
  have hc : (univ : Set S) ⊆ ⋃ x, interior (j x '' U x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hn x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  let e := (Fintype.equivFin (↥s)).symm
  refine ⟨_,⟨⟨fun i => U (e i),fun i => j (e i),fun i => K (e i),fun i => hl (e i),
    fun i => ho (e i),fun i => hb (e i),?_⟩⟩⟩
  intro x
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  exact ⟨i,by dsimp only; rw [hi]; exact mem_interior_iff_mem_nhds.mp hh⟩

end BoundaryArea.Intrinsic
end
end

/-! ## BoundaryCover -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从光滑黎曼度量、标准半空间模型和紧致性构造有限个有界 Lipschitz 边界片。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Metric Manifold Bundle
open scoped NNReal Manifold
namespace BoundaryArea.Seven
open Intrinsic Rigidity
local notation "H7" => EuclideanHalfSpace 7
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace H7 M] [IsManifold I7 1 M]

theorem wall_chart {p x : M} (hp : x ∈ (extChartAt I7 p).source) :
    x ∈ (I7).boundary M ↔ extChartAt I7 p x 0 = 0 := by
  have hr : extChartAt I7 p x ∈ range I7 := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have h₀ : 0 ≤ extChartAt I7 p x 0 := hr
  rw [← ModelWithCorners.compl_interior,mem_compl_iff]
  have he : x ∈ (I7).interior M ↔ extChartAt I7 p x ∈ interior (range I7) :=
    ⟨interior_chart hp,chart_interior hp⟩
  rw [he,interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬0 < extChartAt I7 p x 0 ↔ _
  exact ⟨fun h => le_antisymm (not_lt.mp h) h₀,fun h => by rw [h]; exact lt_irrefl _⟩

variable [RiemannianBundle (fun x : M => TangentSpace I7 x)]
    [IsRiemannianManifold I7 M]
    [hsmooth : IsContMDiffRiemannianBundle I7 2 (Space 7) (fun x : M => TangentSpace I7 x)]

theorem boundary_patch (p : (I7).boundary M) :
    ∃ (U : Set (Space 6)) (j : Space 6 → (I7).boundary M) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ Bornology.IsBounded U ∧ j '' U ∈ 𝓝 p := by
  classical
  haveI : IsContinuousRiemannianBundle (Space 7) (fun x : M => TangentSpace I7 x) := by
    obtain ⟨g,hg,hi⟩ := hsmooth.exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  let φ := extChartAt I7 (p:M)
  obtain ⟨r,hr,K,ht,hK⟩ := chart_lipschitz I7 (p:M)
  let q := projectWall (φ (p:M))
  let U := wall ⁻¹' ball (φ (p:M)) r ∩ ball q 1
  have ho : IsOpen U := (isOpen_ball.preimage wall.continuous).inter isOpen_ball
  have hb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have hz : φ (p:M) 0 = 0 := (wall_chart (mem_extChartAt_source (p:M))).mp p.property
  have hq : q ∈ U := by
    refine ⟨?_,mem_ball_self one_pos⟩
    change wall (projectWall (φ (p:M))) ∈ ball (φ (p:M)) r
    rw [wall_project hz]
    exact mem_ball_self hr
  have hU {u : Space 6} (hu : u ∈ U) :
      wall u ∈ ball (φ (p:M)) r ∩ range I7 := ⟨hu.1,wall_range u⟩
  have hbd (u : Space 6) (hu : u ∈ U) : φ.symm (wall u) ∈ (I7).boundary M := by
    have h₀ : wall u ∈ φ.target := ht (hU hu)
    apply (wall_chart (φ.map_target h₀)).mpr
    change φ (φ.symm (wall u)) 0 = 0
    rw [φ.right_inv h₀,wall_zero]
  let j : Space 6 → (I7).boundary M := fun u =>
    if hu : u ∈ U then ⟨φ.symm (wall u),hbd u hu⟩ else p
  have hj {u : Space 6} (hu : u ∈ U) : (j u:M) = φ.symm (wall u) := by
    simp only [j,dif_pos hu]
  refine ⟨U,j,K * ‖wall‖₊,?_,ho,hb,?_⟩
  · intro u hu v hv
    change edist (j u:M) (j v:M) ≤ _
    rw [hj hu,hj hv,ENNReal.coe_mul, mul_assoc]
    exact (hK (hU hu) (hU hv)).trans (mul_le_mul_of_nonneg_left (wall.lipschitz u v) (by positivity))
  · have hφ : ContinuousAt (fun x : (I7).boundary M => φ (x:M)) p :=
      (continuousAt_extChartAt (I:=I7) (p:M)).comp continuous_subtype_val.continuousAt
    have hproj : ContinuousAt (fun x : (I7).boundary M => projectWall (φ (x:M))) p :=
      projectWall.continuous.continuousAt.comp hφ
    have hn : ∀ᶠ x : (I7).boundary M in 𝓝 p, (x:M) ∈ φ.source :=
      continuous_subtype_val.continuousAt.eventually
        (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I7) (p:M)))
    filter_upwards [hn,hproj.preimage_mem_nhds (ho.mem_nhds hq)] with x hx hy
    refine ⟨_,hy,Subtype.ext ?_⟩
    have he : φ (x:M) 0 = 0 := (wall_chart hx).mp x.property
    rw [hj hy,wall_project he,φ.left_inv hx]

variable (M) [CompactSpace M]
theorem boundary_cover :
    ∃ n : ℕ, Nonempty (Parametrization ((I7).boundary M) 6 (Fin n)) := by
  haveI : CompactSpace ((I7).boundary M) := by
    have hc : IsClosed ((I7).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I7 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact finite_patches boundary_patch

def finiteCharts :
    Parametrization ((I7).boundary M) 6 (Fin (boundary_cover M).choose) :=
  Classical.choice (boundary_cover M).choose_spec

end BoundaryArea.Seven
end
end
