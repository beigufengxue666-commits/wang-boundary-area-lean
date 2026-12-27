import Eight.GeometricReilly
import Eight.IntegralBound
import Eight.Poincare

/-! 使用流形原始几何数据的 Neumann 归约。检验函数、微分与积分均明列。 -/
attribute [local irreducible] Matrix.detRowAlternating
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
local instance dualTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Collar
namespace Problem

def coord : Neumann.Frame (Fin 8) (Space 8) where
  e := fun i => EuclideanSpace.basisFun (Fin 8) ℝ i
  a := fun i => innerSL ℝ (EuclideanSpace.basisFun (Fin 8) ℝ i)
  expand := (EuclideanSpace.basisFun (Fin 8) ℝ).sum_repr'

def rep (u : M → ℝ) (y : M) := u ∘ (extChartAt I8 y).symm

def lap (u : M → ℝ) (y : M) :=
  let g := metricIn I8 y
  divAt coord (gamma g) (grad g (rep u y)) (extChartAt I8 y y)

def bulk (u : M → ℝ) (y : M) :=
  let g := metricIn I8 y
  divAt coord (gamma g) (current coord (gamma g) (grad g (rep u y))) (extChartAt I8 y y)

/-- 沿边界的光滑延拓仅用于中心点处计算。 -/
structure Potential (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] where
  val : M → ℝ
  inside : ∀ y ∈ (I8).interior M, ContDiffAt ℝ 3 (rep val y) (extChartAt I8 y y)
  ext : (I8).boundary M → Space 8 → ℝ
  smooth : ∀ x, ContDiffAt ℝ 3 (ext x) (extChartAt I8 (x:M) (x:M))
  agrees : ∀ x : (I8).boundary M, ext x =ᶠ[𝓝[range I8] (extChartAt I8 (x:M) (x:M))] rep val (x:M)

variable (hc : (height8.boundaryForm M).lower 1)

def wallG (x : (I8).boundary M) := (wall_tube hc x).some.g

theorem wallG_agrees (x : (I8).boundary M) :
    EqOn (wallG hc x) (metricIn I8 (x:M)) (range I8) := (wall_tube hc x).some.ext

theorem wallG_metric (x : (I8).boundary M) :
    MetricAt (wallG hc x) (extChartAt I8 (x:M) (x:M)) := (wall_tube hc x).some.d.metric

def normal (u : Potential M) (x : (I8).boundary M) :=
  let g := wallG hc x
  normalValue g (outer g height8.h) (grad g (u.ext x))

def outward (u : Potential M) (x : (I8).boundary M) :=
  let z := extChartAt I8 (x:M) (x:M)
  let g := wallG hc x
  g z (outer g height8.h z) (current coord (gamma g) (grad g (u.ext x)) z)

def alongWall (u : Potential M) (x : (I8).boundary M) :=
  let z := extChartAt I8 (x:M) (x:M)
  let g := wallG hc x
  (wallFrame (wallG_agrees hc x)).tan
    (field (gamma g) (side g (outer g height8.h) (grad g (u.ext x))) z)

def normalAt (u : Potential M) (x : (I8).boundary M) :=
  normal hc u x (extChartAt I8 (x:M) (x:M))

def normalEnergy (u : Potential M) (x : (I8).boundary M) (e : ℝ) : Prop :=
  let z := extChartAt I8 (x:M) (x:M)
  let g := wallG hc x
  ∃ U : Space 8, height8.h U = 0 ∧ g z U U = e ∧
    ∀ v, height8.h v = 0 → fderiv ℝ (normal hc u x) z v = g z U v


/-- 只规定边界处的法向导数值。此定义在同一平面图中比较两个函数的芽。 -/
def Prescribed (u : Potential M) (f : M → ℝ) (c : ℝ) : Prop :=
  ∀ x : (I8).boundary M, normal hc u x =ᶠ[
    𝓝[{y | height8.h y = 0}] (extChartAt I8 (x:M) (x:M))]
    fun y => rep f (x:M) y - c

theorem prescribed_value {u : Potential M} {f : M → ℝ} {c : ℝ}
    (h : Prescribed hc u f c) (x : (I8).boundary M) :
    normalAt hc u x = f (x:M) - c := by
  have h₀ := (h x).eq_of_nhdsWithin (height8.zero_height x)
  rw [rep,Function.comp_apply,(extChartAt I8 (x:M)).left_inv (mem_extChartAt_source _)] at h₀
  exact h₀

theorem prescribed_energy {u : Potential M} {f : M → ℝ} {c : ℝ}
    (h : Prescribed hc u f c) (x : (I8).boundary M) {e : ℝ}
    (he : wallEnergy f x e) : normalEnergy hc u x e := by
  obtain ⟨A,U,hA,hU,hd,hG⟩ := he
  let z := extChartAt I8 (x:M) (x:M)
  let S := {y | height8.h y = 0}
  have h₀ : z ∈ S := height8.zero_height x
  have hg := wallG_metric hc x
  have hw := wallG_agrees hc x (show extChartAt I8 (x:M) (x:M) ∈ range I8 from mem_range_self _)
  have hn : DifferentiableAt ℝ (normal hc u x) z :=
    (normal_jet hg (outer_diff hg height8.nonzero)
      ((grad_regular hg (u.smooth x)).differentiableAt (by norm_num))).1
  have hD : HasFDerivWithinAt (normal hc u x) A S z :=
    (hA.sub_const c).congr_of_eventuallyEq (h x) ((h x).eq_of_nhdsWithin h₀)
  refine ⟨U,hU,?_,?_⟩
  · rw [hw]
    exact hG
  intro v hv
  have hl : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hz : z = z + (0:ℝ) • v := by simp
  have hs : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ S := by
    apply Eventually.of_forall
    intro t
    change height8.h (z+t • v) = 0
    rw [map_add,map_smul,hv,smul_zero,add_zero]
    exact h₀
  have hv' := (hn.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hz).unique
    (hD.comp_hasDerivAt_of_eq 0 hl hs hz)
  rw [hw]
  exact hv'.trans (hd v hv)

theorem boundary_bound (u : Potential M) (x : (I8).boundary M) {e : ℝ}
    (he : normalEnergy hc u x e) :
    7 * (normalAt hc u x)^2 - e ≤ outward hc u x - alongWall hc u x := by
  obtain ⟨U,_,hU,hd⟩ := he
  rw [← hU]
  exact surface_reilly hc (wallG_agrees hc x) (wallG_metric hc x) coord (u.smooth x) U hd

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

def ByParts (μ : Measure M) : Prop :=
  ∀ u : Potential M, Stokes μ (surface ((I8).boundary M)) (bulk u.val) (outward hc u) (alongWall hc u) ∧
    (∫ y, lap u.val y ∂μ) = (∫ x, normalAt hc u x ∂surface ((I8).boundary M))

def NeumannApprox (μ : Measure M) (f : M → ℝ) : Prop :=
  ∃ (K : Submodule ℝ (Sq μ)) (v : Sq μ),
    OnlyConstants K ∧
    ∀ z ∈ K, ∃ u : Potential M,
      (∀ᵐ y ∂μ, lap u.val y = (v-z) y) ∧
      Prescribed hc u f (avg (surface ((I8).boundary M)) (fun x => f (x:M)))

theorem of_neumann (hr : RicciSign I8 M)
    (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) (hs : ByParts hc μ)
    [IsFiniteMeasure (surface ((I8).boundary M))] (hne : (surface ((I8).boundary M)).real univ ≠ 0)
    {f e : ((I8).boundary M) → ℝ} (hf : Integrable f (surface ((I8).boundary M)))
    (he : Integrable (Score (surface ((I8).boundary M)) f e) (surface ((I8).boundary M)))
    {F : M → ℝ} (hF : f = fun x : (I8).boundary M => F (x:M))
    (hder : ∀ x, wallEnergy F x (e x))
    (ha : NeumannApprox hc μ F) :
    Tested (surface ((I8).boundary M)) f e := by
  subst f
  obtain ⟨K,v,hk,h⟩ := ha
  have hv : (∫ y, v y ∂μ) = 0 := by
    obtain ⟨u,hu,hl⟩ := h 0 K.zero_mem
    rw [sub_zero] at hu
    rw [← integral_congr_ae hu,(hs u).2]
    simp_rw [prescribed_value hc hl]
    exact centered hf hne
  apply Neumann.tested K hk v hv hf he
  intro z hz
  obtain ⟨u,hu,hl⟩ := h z hz
  refine ⟨_,_,_,(hs u).1,?_,?_⟩
  · filter_upwards [hin,hu] with y hy hval
    rw [← hval]
    exact interior_reilly hr hy coord (u.inside y hy)
  · exact Eventually.of_forall fun x => by
      rw [← prescribed_value hc hl x]
      exact boundary_bound hc u x (prescribed_energy hc hl x (hder x))

end Problem

end BoundaryArea.Eight
end
