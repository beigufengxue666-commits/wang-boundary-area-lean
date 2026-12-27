import Eight.WallFlux
import Eight.Gradient
import Eight.Parallel
import Eight.Setup

/-! 边界分解中出现的法向分量和切向场均取真实乘积，显式求协变导数。 -/
noncomputable section
set_option maxHeartbeats 1700000
open ContinuousLinearMap Set Filter Topology
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {g : E → Form E} {X N : E → E} {x : E}

def normalValue (g : E → Form E) (N X : E → E) (x : E) := g x (N x) (X x)

def side (g : E → Form E) (N X : E → E) (x : E) :=
  normalValue g N X x • (X x - normalValue g N X x • N x)

theorem normal_jet (hg : MetricAt g x) (hn : DifferentiableAt ℝ N x)
    (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (normalValue g N X) x ∧ ∀ v,
    fderiv ℝ (normalValue g N X) x v =
      g x (field (gamma g) N x v) (X x) + g x (N x) (field (gamma g) X x v) := by
  have h := (((hg.smooth.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    hn.hasFDerivAt).clm_apply hX.hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  intro v
  unfold normalValue
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,comp_apply,flip_apply,field,nabla_apply,
    map_add,hg.rule]
  ring

theorem normal_kill (hg : MetricAt g x) (hn : DifferentiableAt ℝ N x)
    (hu : ∀ᶠ y in 𝓝 x, g y (N y) (N y) = 1) (v : E) :
    g x (N x) (field (gamma g) N x v) = 0 := by
  have he : normalValue g N N =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := hu
  have h := (normal_jet hg hn hn).2 v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,hg.pos.symm (field _ _ _ v)] at h
  linarith

theorem side_jet (hg : MetricAt g x) (hn : DifferentiableAt ℝ N x)
    (hX : DifferentiableAt ℝ X x) (v : E) :
    let l := normalValue g N X x
    let d := fderiv ℝ (normalValue g N X) x
    field (gamma g) (side g N X) x v =
      d v • (X x - l • N x) + l •
        (field (gamma g) X x v - d v • N x - l • field (gamma g) N x v) := by
  let L := normalValue g N X
  have hL : HasFDerivAt L (fderiv ℝ L x) x := (normal_jet hg hn hX).1.hasFDerivAt
  have hd := hL.fun_smul (hX.hasFDerivAt.fun_sub (hL.fun_smul hn.hasFDerivAt))
  dsimp only [field,nabla_apply,side]
  rw [show fderiv ℝ (side g N X) x = _ from hd.fderiv]
  simp only [add_apply,sub_apply,smul_apply,smulRight_apply,map_sub,map_smul,smul_sub,smul_add,L]
  abel

theorem boundary_reilly (p : Frame ι E) (hg : MetricAt g x)
    (hn : DifferentiableAt ℝ N x) (hX : DifferentiableAt ℝ X x)
    (hu : ∀ᶠ y in 𝓝 x, g y (N y) (N y) = 1) (b : Adapted (g x) (N x))
    (U : E) (hd : ∀ v, g x (N x) v = 0 →
      fderiv ℝ (normalValue g N X) x v = g x U v)
    (hc : ∀ v, g x (N x) v = 0 → g x v v ≤ g x v (field (gamma g) N x v)) :
    7 * (normalValue g N X x)^2 - g x U U ≤
      g x (N x) (current p (gamma g) X x) - b.tan (field (gamma g) (side g N X) x) := by
  apply b.bound p hg.pos (field (gamma g) X x) (field (gamma g) N x)
    (field (gamma g) (side g N X) x) (fderiv ℝ (normalValue g N X) x)
    _ (X x) (X x - normalValue g N X x • N x) U rfl (sub_add_cancel _ _).symm
    (fun v _ => normal_kill hg hn hu v) (fun v _ => (normal_jet hg hn hX).2 v)
    (fun v _ => side_jet hg hn hX v) hd hc

end BoundaryArea.Neumann
end

/-! 把通量估计的法向场固定为边界坐标高度的负单位梯度。 -/
noncomputable section
set_option maxHeartbeats 1700000
open ContinuousLinearMap Set Filter Topology
namespace BoundaryArea.Neumann
open LC Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {g : E → Form E} {X : E → E} {x : E} {h : E →L[ℝ] ℝ}

def outer (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) := -inward g h x

theorem outer_pair (hg : Positive (g x)) (v : E) :
    g x (outer g h x) v = -((spanNorm g h x)⁻¹ * h v) := by
  rw [outer,map_neg,neg_apply,inward_pair hg]

theorem outer_unit (hg : MetricAt g x) (hh : h ≠ 0) :
    ∀ᶠ y in 𝓝 x, g y (outer g h y) (outer g h y) = 1 := by
  filter_upwards [hg.positive] with y hy
  simp only [outer,map_neg,neg_apply,neg_neg,Fermi.unit hy hh]

theorem outer_diff (hg : MetricAt g x) (hh : h ≠ 0) :
    DifferentiableAt ℝ (outer g h) x :=
  ((inward_smooth hg hh).differentiableAt (by norm_num)).neg

theorem outer_zero (hg : MetricAt g x) (hh : h ≠ 0) (v : E) :
    g x (outer g h x) v = 0 ↔ h v = 0 := by
  rw [outer_pair hg.pos,neg_eq_zero,mul_eq_zero]
  simp only [(span_pos hg.pos hh).ne', inv_eq_zero, false_or]

theorem form_outer (hg : MetricAt g x) (hh : h ≠ 0) (v : E) (hv : h v = 0) :
    g x v (field (gamma g) (outer g h) x v) = (spanNorm g h x)⁻¹ * h (gamma g x v v) := by
  have he : normalValue g (outer g h) (fun _ => v) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [hg.positive] with y hy
    change g y (outer g h y) v = 0
    rw [outer_pair hy,hv,mul_zero,neg_zero]
  have hd := (normal_jet hg (outer_diff hg hh) (differentiableAt_const (c:=v))).2 v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,hg.pos.symm (field _ _ _ v) v,
    outer_pair hg.pos] at hd
  have hr : field (gamma g) (fun _ => v) x v = gamma g x v v := by
    rw [field,nabla_apply,fderiv_const_apply,zero_apply,zero_add]
  rw [hr] at hd
  linarith

theorem wall_reilly (p : Frame ι E) (hg : MetricAt g x) (hh : h ≠ 0)
    (hX : DifferentiableAt ℝ X x) (b : Adapted (g x) (outer g h x))
    (U : E) (hd : ∀ v, h v = 0 →
      fderiv ℝ (normalValue g (outer g h) X) x v = g x U v)
    (hc : ConvexWall g h x) :
    7 * (normalValue g (outer g h) X x)^2 - g x U U ≤
      g x (outer g h x) (current p (gamma g) X x) -
        b.tan (field (gamma g) (side g (outer g h) X) x) := by
  apply boundary_reilly p hg (outer_diff hg hh) hX (outer_unit hg hh) b U
  · exact fun v hv => hd _ ((outer_zero hg hh v).mp hv)
  intro v hv
  have he := (outer_zero hg hh v).mp hv
  rw [form_outer hg hh v he]
  exact hc v he

end BoundaryArea.Neumann
end

/-! 在内点的实际黎曼度量中验证 Ricci 项的符号。 -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
open Set Filter Topology Manifold Bundle Module
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Neumann
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]

theorem chart_expansion (x : M) (e : Fin 8 → TangentSpace I8 x) (ho : Orthonormal ℝ e)
    (z : Space 8) :
    ∑ i, metricIn I8 x (extChartAt I8 x x) (coframe I8 x (e i)) z •
      coframe I8 x (e i) = z := by
  have he : Fintype.card (Fin 8) = finrank ℝ (TangentSpace I8 x) := by
    rw [Fintype.card_fin,Height.tangent_dim]
  have htop : ⊤ ≤ Submodule.span ℝ (range e) := by
    have hs := (basisOfOrthonormalOfCardEqFinrank ho he).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at hs
    exact hs.ge
  let b := OrthonormalBasis.mk ho htop
  have hb : (b : Fin 8 → TangentSpace I8 x) = e := OrthonormalBasis.coe_mk _ _
  obtain ⟨v,rfl⟩ := (coframe I8 x).surjective z
  have h := congrArg (coframe I8 x) (b.sum_repr' v)
  simpa only [hb,map_sum,map_smul,metric_center] using h

def ricFrame (x : M) (e : Fin 8 → TangentSpace I8 x) (ho : Orthonormal ℝ e) :
    Frame (Fin 8) (Space 8) where
  e := fun i => coframe I8 x (e i)
  a := fun i => metricIn I8 x (extChartAt I8 x x) (coframe I8 x (e i))
  expand := chart_expansion x e ho

theorem ric_sign_chart (hr : RicciSign I8 M) {x : M} (hx : x ∈ (I8).interior M)
    (e : Fin 8 → TangentSpace I8 x) (ho : Orthonormal ℝ e) (v : Space 8) :
    let z := extChartAt I8 x x
    let g := metricIn I8 x
    0 ≤ (ricFrame x e ho).tr (radialOp (gamma g z) (fderiv ℝ (gamma g) z) v) := by
  obtain ⟨a,rfl⟩ := (coframe I8 x).surjective v
  have hi : range I8 ∈ 𝓝 (extChartAt I8 x x) := mem_interior_iff_mem_nhds.mp hx
  have he (w : Space 8) : coframe I8 x (liftAt I8 x x w) = w :=
    (coframe I8 x).apply_symm_apply w
  dsimp only
  rw [Frame.value]
  refine (hr x a e ho).trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  change inner ℝ (operator I8 x a (e i)) (e i) = _
  rw [real_inner_comm,← metric_center I8 x,operator_eq,he,curvatureOn_eq hi]
  rfl

variable [IsContMDiffRiemannianBundle I8 2 (Space 8) (fun y : M => TangentSpace I8 y)]

theorem interior_reilly (hr : RicciSign I8 M) {x : M} (hx : x ∈ (I8).interior M)
    (p : Frame (Fin 8) (Space 8)) {u : Space 8 → ℝ}
    (hu : ContDiffAt ℝ 3 u (extChartAt I8 x x)) :
    let z := extChartAt I8 x x
    let g := metricIn I8 x
    divAt p (gamma g) (current p (gamma g) (grad g u)) z ≤
      (divAt p (gamma g) (grad g u) z)^2 := by
  haveI : FiniteDimensional ℝ (TangentSpace I8 x) :=
    FiniteDimensional.of_injective (coframe I8 x).toLinearEquiv.toLinearMap (coframe I8 x).injective
  let e : OrthonormalBasis (Fin 8) ℝ (TangentSpace I8 x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I8 x)).reindex (finCongr (Height.tangent_dim I8 x))
  exact gradient_reilly p (ricFrame x e e.orthonormal) (interiorMetric I8 hx)
    hu (fun _ _ => rfl) (ric_sign_chart hr hx e e.orthonormal _)

end BoundaryArea.Eight
end

/-! 用中心图和实际边界第二基本形式实现边界通量估计。 -/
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

local instance surfaceTermTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Fermi ExitCoordinates
variable {p : (I8).boundary M} {g : Space 8 → Form (Space 8)}
local notation "x₀" => extChartAt I8 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem outer_chart (he : EqOn g (metricIn I8 (p:M)) (range I8)) :
    outer g height8.h x₀ = coframe I8 (p:M) (height8.normal (p:M)) := by
  have hm := he (show x₀ ∈ range I8 from mem_range_self _)
  have hu : up g height8.h x₀ = -coframe I8 (p:M) (height8.raw (p:M)) := by
    unfold up
    rw [hm,Height.raw,ContinuousLinearEquiv.apply_symm_apply,map_neg,neg_neg]
  rw [outer,inward,span_raw he,hu,Height.normal,map_smul,smul_neg,neg_neg]

def wallFrame (he : EqOn g (metricIn I8 (p:M)) (range I8)) :
    Adapted (g x₀) (outer g height8.h x₀) := by
  let e := fun i => coframe I8 (p:M) (terminalBasis p i)
  have hh : outer g height8.h x₀ = e 0 := by
    rw [outer_chart he]
    simp [e,terminalBasis]
  have hm := he (show x₀ ∈ range I8 from mem_range_self _)
  have h (i j : Fin 8) : g x₀ (e i) (e j) = if i = j then 1 else 0 := by
    unfold e
    rw [hm,metric_center,orthonormal_iff_ite.mp (terminal_orth p)]
  refine ⟨fun i => e i.succ,?_,?_,?_,?_⟩
  · rw [hh,h,if_pos rfl]
  · intro i
    rw [hh,h,if_neg (Fin.succ_ne_zero i).symm]
  · intro i
    rw [h,if_pos rfl]
  intro u
  rw [hh,hm]
  have hr := chart_expansion (p:M) (terminalBasis p) (terminal_orth p) u
  rw [Fin.sum_univ_succ] at hr
  exact hr

theorem surface_reilly (hc : (height8.boundaryForm M).lower 1)
    (he : EqOn g (metricIn I8 (p:M)) (range I8)) (hg : MetricAt g x₀)
    (q : Frame (Fin 8) (Space 8)) {u : Space 8 → ℝ} (hu : ContDiffAt ℝ 3 u x₀)
    (U : Space 8) (hd : ∀ v, height8.h v = 0 →
      fderiv ℝ (normalValue g (outer g height8.h) (grad g u)) x₀ v = g x₀ U v) :
    7 * (normalValue g (outer g height8.h) (grad g u) x₀)^2 - g x₀ U U ≤
      g x₀ (outer g height8.h x₀) (current q (gamma g) (grad g u) x₀) -
        (wallFrame he).tan (field (gamma g) (side g (outer g height8.h) (grad g u)) x₀) :=
  wall_reilly q hg height8.nonzero ((grad_regular hg hu).differentiableAt (by norm_num))
    (wallFrame he) U hd (convex_wall8 hc he hg)

end BoundaryArea.Eight
end
