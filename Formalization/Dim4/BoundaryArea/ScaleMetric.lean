import BoundaryArea.UnitAreaFour

/-! 放大切丛度量，验证光滑性、距离拓扑及黎曼距离公式。 -/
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

/-- 保留切空间及拓扑，对每条纤维上的内积乘以 k²。 -/
def bundle (hk : 0 < k) : RiemannianBundle (fun y : M => TangentSpace I4 y) where
  g := {
    inner := fun p => k^2 • G.g.inner p
    symm := by
      intro p v w
      change k^2 * G.g.inner p v w = k^2 * G.g.inner p w v
      rw [G.g.symm p v w]
    pos := fun p v h => mul_pos (sq_pos_of_pos hk) (G.g.pos p v h)
    continuousAt := fun p => continuousAt_const.mul (G.g.continuousAt p)
    isVonNBounded := by
      intro p
      rw [NormedSpace.isVonNBounded_iff']
      refine ⟨1/k,fun v hv => ?_⟩
      change k^2 * inner ℝ v v < 1 at hv
      rw [real_inner_self_eq_norm_sq,← mul_pow] at hv
      rw [le_div_iff₀ hk,mul_comm]
      nlinarith [sq_nonneg (k * ‖v‖ - 1)]
  }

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

omit [IsManifold I4 3 M] H in
theorem speed {p : M} (v : TangentSpace I4 p) :
    (letI := bundle (M:=M) hk; ‖v‖) = k * ‖v‖ := by
  let r := ‖v‖
  have he : inner ℝ v v = r^2 := real_inner_self_eq_norm_sq v
  have hr : 0 ≤ r := norm_nonneg _
  letI := bundle (M:=M) hk
  have hs : ‖v‖^2 = (k * r)^2 := by
    rw [← real_inner_self_eq_norm_sq,mul_pow,← he]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk.le hr)).mp hs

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

/-- 同一拓扑上的放大距离。 -/
def distance (M : Type*) [MetricSpace M] (hk : 0 < k) : MetricSpace M :=
  MetricSpace.ofDistTopology (fun x y : M => k * dist x y)
    (fun x => by simp)
    (fun x y => by dsimp only; rw [dist_comm])
    (fun x y z => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hk.le)
    (fun s => by
      rw [Metric.isOpen_iff]
      constructor
      · intro h x hx
        obtain ⟨r,hr,hr'⟩ := h x hx
        refine ⟨k*r,mul_pos hk hr,fun y hy => hr' ?_⟩
        rw [mem_ball,dist_comm]
        exact (mul_lt_mul_iff_right₀ hk).mp hy
      · intro h x hx
        obtain ⟨r,hr,hr'⟩ := h x hx
        refine ⟨r/k,div_pos hr hk,fun y hy => hr' y ?_⟩
        rw [mem_ball,dist_comm,lt_div_iff₀ hk,mul_comm] at hy
        exact hy)
    (fun x y h => dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk.ne'))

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

omit [IsManifold I4 3 M] H in
theorem enorm_speed {p : M} (v : TangentSpace I4 p) :
    (letI := bundle (M:=M) hk; ‖v‖ₑ) = ENNReal.ofReal k * ‖v‖ₑ := by
  rw [← ofReal_norm_eq_enorm v, ← ENNReal.ofReal_mul hk.le,← speed hk v]
  letI := bundle (M:=M) hk
  exact (ofReal_norm_eq_enorm v).symm

omit [IsManifold I4 3 M] H in
theorem intrinsic_distance (x y : M) :
    (letI := bundle (M:=M) hk; riemannianEDist I4 x y) =
    ENNReal.ofReal k * riemannianEDist I4 x y := by
  have h : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'
  dsimp only
  rw [riemannianEDist_def, riemannianEDist_def, ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro γ
  rw [ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  exact enorm_speed hk _

omit [IsManifold I4 3 M] H in
theorem riemannian [IsRiemannianManifold I4 M] :
    letI := bundle (M:=M) hk
    letI := distance M hk
    IsRiemannianManifold I4 M := by
  have h (x y : M) : ENNReal.ofReal (k * dist x y) =
      (letI := bundle (M:=M) hk; riemannianEDist I4 x y) := by
    rw [ENNReal.ofReal_mul hk.le,← edist_dist,IsRiemannianManifold.out (I:=I4),
      intrinsic_distance hk x y]
  letI := bundle (M:=M) hk
  letI := distance M hk
  exact ⟨fun x y => (edist_dist x y).trans (h x y)⟩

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
variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
local notation "F₂" => (F →L[ℝ] F →L[ℝ] ℝ)
theorem smooth_criterion (G : RiemannianBundle E) :
    (letI := G; IsContMDiffRiemannianBundle I4 3 F E) ↔
    ContMDiff I4 ((I4).prod 𝓘(ℝ, F₂)) 3 (fun b => TotalSpace.mk' F₂ b (G.g.inner b)) := by
  letI := G
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := h.exists_contMDiff
    have he' : G.g.inner = g := funext fun p =>
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => he p v w
    rw [he']
    exact hg
  · exact fun h => ⟨G.g.inner,h,fun _ _ _ => rfl⟩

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
variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
local notation "F₂" => (F →L[ℝ] F →L[ℝ] ℝ)
theorem scaled_smooth (G G' : RiemannianBundle E) {a : ℝ}
    (he : ∀ p, G'.g.inner p = a • G.g.inner p)
    (h : letI := G; IsContMDiffRiemannianBundle I4 3 F E) :
    letI := G'
    IsContMDiffRiemannianBundle I4 3 F E := by
  apply (smooth_criterion G').mpr
  simp_rw [he]
  exact ContMDiff.const_smul_section (s:=G.g.inner) (a:=a) ((smooth_criterion G).mp h)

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

theorem smooth :
    letI := bundle (M:=M) hk
    IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y) :=
  scaled_smooth (F:=Space 4) G (bundle (M:=M) hk) (a:=k^2) (fun _ => rfl) H

end Rescale
end BoundaryArea.Four
end
