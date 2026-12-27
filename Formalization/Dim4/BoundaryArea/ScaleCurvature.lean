import BoundaryArea.ScaleMetric

/-! 联络、曲率和第二基本形式的常数缩放律。 -/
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    {k : ℝ} (hk : 0 < k)

/-- Koszul 公式两边共同放大，联络系数不变。 -/
theorem symbols_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : Form E} (h : Positive g) (a : E →L[ℝ] Form E)
    {c : ℝ} (hc : 0 < c) : symbols (c • g) (c • a) = symbols g a := by
  have h' : Positive (c • g) := by
    constructor
    · intro u v
      change c * g u v = c * g v u
      rw [h.symm]
    · exact fun u hu => mul_pos hc (h.pos u hu)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply h'.inject
  apply ContinuousLinearMap.ext
  intro w
  rw [koszul h']
  change (1/2:ℝ) * (c * a u v w + c * a v u w - c * a w u v) =
      c * g (symbols g a u v) w
  rw [koszul h]
  ring

omit H in
theorem metric (p : M) :
    (letI := bundle (M:=M) hk; metricIn I4 p) = k^2 • metricIn I4 p := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

end Rescale
end BoundaryArea.Four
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem connection (p : M) :
    (letI := bundle (M:=M) hk; gammaOn (metricIn I4 p) (range I4)) =ᶠ[𝓝[range I4] (extChartAt I4 p p)]
      gammaOn (metricIn I4 p) (range I4) := by
  rw [metric hk p]
  filter_upwards [positive_in I4 p,self_mem_nhdsWithin] with x h hx
  unfold gammaOn
  exact (congrArg (symbols (k^2 • metricIn I4 p x))
    (fderivWithin_const_smul_field (f:=metricIn I4 p) (k^2) ((I4).uniqueDiffOn _ hx))).trans
      (symbols_scale h _ (sq_pos_of_pos hk))

omit H in
theorem curvature (p : M) :
    (letI := bundle (M:=M) hk; curvatureOn (metricIn I4 p) (range I4) (extChartAt I4 p p)) =
    curvatureOn (metricIn I4 p) (range I4) (extChartAt I4 p p) := by
  have h := connection hk p
  have h₀ := h.self_of_nhdsWithin (mem_range_self _)
  unfold curvatureOn
  exact congrArg₂ curvatureForm h₀ (h.fderivWithin_eq (𝕜:=ℝ) h₀)

end Rescale
end BoundaryArea.Four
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem ricci (hr : RicciSign I4 M) :
    letI := bundle (M:=M) hk
    letI := distance M hk
    RicciSign I4 M := by
  intro p u e h
  have H₀ : ∀ i j, k^2 * inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    letI := bundle (M:=M) hk
    exact orthonormal_iff_ite.mp h
  have he : Orthonormal ℝ (fun i => k • e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq]
    exact H₀ i j
  have hi := hr p u _ he
  refine hi.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  change inner ℝ (operator I4 p u (k • e i)) (k • e i) =
    k^2 * inner ℝ ((letI := bundle (M:=M) hk; operator I4 p u) (e i)) (e i)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,← mul_assoc,← sq]
  dsimp only
  rw [operator_eq,operator_eq,curvature hk p]

end Rescale
end BoundaryArea.Four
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem raw_vector (p : M) :
    k^2 • (letI := bundle (M:=M) hk; height4.raw p) = height4.raw p := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, height4.raw_inner]
  letI := bundle (M:=M) hk
  exact height4.raw_inner p v

omit H in
theorem inverse_speed (p : M) :
    (letI := bundle (M:=M) hk; ‖height4.raw p‖⁻¹) = k * ‖height4.raw p‖⁻¹ := by
  let w := (letI := bundle (M:=M) hk; height4.raw p)
  have hw : k^2 • w = height4.raw p := raw_vector hk p
  have hs : (letI := bundle (M:=M) hk; ‖height4.raw p‖) = k * ‖w‖ :=
    speed hk w
  rw [hs,← hw,norm_smul,Real.norm_of_nonneg (sq_nonneg k),sq,mul_assoc,
    _root_.mul_inv_rev k (k * ‖w‖), mul_comm _ k⁻¹, mul_inv_cancel_left₀ hk.ne']

end Rescale
end BoundaryArea.Four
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    {k : ℝ} (hk : 0 < k)

/-- 用高度函数写成不涉及单位标架的边界条件。 -/
def wall (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    (k : ℝ) : Prop :=
  ∀ x : (I4).boundary M, ∀ v : TangentSpace I4 (x:M),
    height4.h (coframe I4 (x:M) v) = 0 →
    k * ‖v‖^2 ≤ ‖height4.raw (x:M)‖⁻¹ * height4.h
        (gammaOn (metricIn I4 (x:M)) (range I4) (extChartAt I4 (x:M) (x:M))
          (coframe I4 (x:M) v) (coframe I4 (x:M) v))

theorem wall_iff : wall M k ↔ (height4.boundaryForm M).lower k := by
  constructor
  · intro h x u
    exact h x u ((height4.tangent_iff x _).mp u.property)
  · intro h x v hv
    exact h x ⟨v,(height4.tangent_iff x v).mpr hv⟩

omit H in
theorem lower (hc : wall M k) :
    letI := bundle (M:=M) hk
    letI := distance M hk
    wall M 1 := by
  intro x v hv
  have hg := (connection hk (x:M)).self_of_nhdsWithin (mem_range_self _)
  rw [one_mul,speed hk v]
  erw [inverse_speed hk (x:M),hg,mul_pow,sq k,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc x v hv) hk.le

end Rescale
end BoundaryArea.Four
end
