import Eight.Projection
import Eight.Area

attribute [local irreducible] Matrix.detRowAlternating


/-! ## UnitAreaEight -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维归一化面积上界与等号刚性。此处显式保留距离函数的边界方差条件。 -/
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

local instance comparisonTwoY22 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M] [CompactSpace M]

theorem boundary_measure_ne_top [MeasurableSpace M] [BorelSpace M] :
    μH[(7:ℝ)] ((I8).boundary M) ≠ ⊤ := by
  haveI : CompactSpace ((I8).boundary M) := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  have h : (surface ((I8).boundary M)) univ ≠ ⊤ := measure_ne_top _ _
  rw [surface,subspace_area] at h
  simpa using h

theorem sphere_measure_ne_top : μH[(7:ℝ)] (sphere (0:Space 8) 1) ≠ ⊤ := by
  haveI := dim_eight
  haveI := sphere_finite (m:=7) (E:=Space 8)
  have h : (surface Dir) univ ≠ ⊤ := measure_ne_top _ _
  unfold surface Dir UnitDir at h
  rw [subspace_area] at h
  simpa using h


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

local instance comparisonTwoY23 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I8 M] [CompactSpace M]

variable [Nonempty ((I8).boundary M)]

def wallSpectrum (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∀ p : (I8).boundary M, Collar.Spectral (surface ((I8).boundary M))
    (fun x => half (p,x)) (fun x => Proxy.angle (fun y => infDist y ((I8).boundary M)) ((x:M),(p:M)))

/-- 八维归一化定理。边界上的形算子以外法向定义。 -/
theorem boundary_area8 [MeasurableSpace M] [BorelSpace M]
    (hspec : ∀ p, Collar.Spectral (surface ((I8).boundary M))
      (fun x => half (p,x)) (fun x => measuredCos (p,x)))
    (hr : RicciSign I8 M) (hc : (height8.boundaryForm M).lower 1) :
    let A := (μH[(7:ℝ)] ((I8).boundary M)).toReal
    let S := (μH[(7:ℝ)] (sphere (0:Space 8) 1)).toReal
    A ≤ S ∧ (A = S ↔ RoundAt ((I8).interior M) (0:Space 8) 1) :=
  area_from_slices8 hc hr (fun q => ExitCoordinates.inner_slices hc referenceDir q hr) hspec

/-- Borel 结构取自度量。不经 toReal 表述，并显式断言球面面积有限。 -/
theorem unit_area_rigidity8 (hspec : wallSpectrum M)
    (hr : RicciSign I8 M) (hc : (height8.boundaryForm M).lower 1) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(7:ℝ)] ((I8).boundary M)
    let S := μH[(7:ℝ)] (sphere (0:Space 8) 1)
    A ≤ S ∧ S < ⊤ ∧ (A = S ↔ RoundAt ((I8).interior M) (0:Space 8) 1) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have ha := boundary_measure_ne_top (M:=M)
  have hs := sphere_measure_ne_top
  have key : ∀ p, Collar.Spectral (surface ((I8).boundary M))
      (fun x => half (p,x)) (fun x => measuredCos (p,x)) := by
    unfold measuredCos
    rw [show depthM (M:=M) = fun y => infDist y ((I8).boundary M) from funext depthM_eq_inf]
    exact hspec
  obtain ⟨h₁,h₂⟩ := boundary_area8 key hr hc
  exact ⟨(ENNReal.toReal_le_toReal ha hs).mp h₁,lt_top_iff_ne_top.mpr hs,
    fun h => h₂.mp (congrArg ENNReal.toReal h),
    fun h => le_antisymm ((ENNReal.toReal_le_toReal ha hs).mp h₁)
      ((ENNReal.toReal_le_toReal hs ha).mp (h₂.mpr h).ge)⟩

end BoundaryArea.Eight
end
end

/-! ## ScaleMetric -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 放大切丛度量，验证光滑性、距离拓扑及黎曼距离公式。 -/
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

/-- 保留切空间及拓扑，对每条纤维上的内积乘以 k²。 -/
def bundle (hk : 0 < k) : RiemannianBundle (fun y : M => TangentSpace I8 y) where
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

omit [IsManifold I8 3 M] H in
theorem speed {p : M} (v : TangentSpace I8 p) :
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

omit [IsManifold I8 3 M] H in
theorem enorm_speed {p : M} (v : TangentSpace I8 p) :
    (letI := bundle (M:=M) hk; ‖v‖ₑ) = ENNReal.ofReal k * ‖v‖ₑ := by
  rw [← ofReal_norm_eq_enorm v, ← ENNReal.ofReal_mul hk.le,← speed hk v]
  letI := bundle (M:=M) hk
  exact (ofReal_norm_eq_enorm v).symm

omit [IsManifold I8 3 M] H in
theorem intrinsic_distance (x y : M) :
    (letI := bundle (M:=M) hk; riemannianEDist I8 x y) =
    ENNReal.ofReal k * riemannianEDist I8 x y := by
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

omit [IsManifold I8 3 M] H in
theorem riemannian [IsRiemannianManifold I8 M] :
    letI := bundle (M:=M) hk
    letI := distance M hk
    IsRiemannianManifold I8 M := by
  have h (x y : M) : ENNReal.ofReal (k * dist x y) =
      (letI := bundle (M:=M) hk; riemannianEDist I8 x y) := by
    rw [ENNReal.ofReal_mul hk.le,← edist_dist,IsRiemannianManifold.out (I:=I8),
      intrinsic_distance hk x y]
  letI := bundle (M:=M) hk
  letI := distance M hk
  exact ⟨fun x y => (edist_dist x y).trans (h x y)⟩

end Rescale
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
namespace Rescale
variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 8) B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
local notation "F₂" => (F →L[ℝ] F →L[ℝ] ℝ)
theorem smooth_criterion (G : RiemannianBundle E) :
    (letI := G; IsContMDiffRiemannianBundle I8 3 F E) ↔
    ContMDiff I8 ((I8).prod 𝓘(ℝ, F₂)) 3 (fun b => TotalSpace.mk' F₂ b (G.g.inner b)) := by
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
namespace Rescale
variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 8) B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
local notation "F₂" => (F →L[ℝ] F →L[ℝ] ℝ)
theorem scaled_smooth (G G' : RiemannianBundle E) {a : ℝ}
    (he : ∀ p, G'.g.inner p = a • G.g.inner p)
    (h : letI := G; IsContMDiffRiemannianBundle I8 3 F E) :
    letI := G'
    IsContMDiffRiemannianBundle I8 3 F E := by
  apply (smooth_criterion G').mpr
  simp_rw [he]
  exact ContMDiff.const_smul_section (s:=G.g.inner) (a:=a) ((smooth_criterion G).mp h)

end Rescale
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

theorem smooth :
    letI := bundle (M:=M) hk
    IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) :=
  scaled_smooth (F:=Space 8) G (bundle (M:=M) hk) (a:=k^2) (fun _ => rfl) H

end Rescale
end BoundaryArea.Eight
end
end

/-! ## ScaleCurvature -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 联络、曲率和第二基本形式的常数缩放律。 -/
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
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
    (letI := bundle (M:=M) hk; metricIn I8 p) = k^2 • metricIn I8 p := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

end Rescale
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem connection (p : M) :
    (letI := bundle (M:=M) hk; gammaOn (metricIn I8 p) (range I8)) =ᶠ[𝓝[range I8] (extChartAt I8 p p)]
      gammaOn (metricIn I8 p) (range I8) := by
  rw [metric hk p]
  filter_upwards [positive_in I8 p,self_mem_nhdsWithin] with x h hx
  unfold gammaOn
  exact (congrArg (symbols (k^2 • metricIn I8 p x))
    (fderivWithin_const_smul_field (f:=metricIn I8 p) (k^2) ((I8).uniqueDiffOn _ hx))).trans
      (symbols_scale h _ (sq_pos_of_pos hk))

omit H in
theorem curvature (p : M) :
    (letI := bundle (M:=M) hk; curvatureOn (metricIn I8 p) (range I8) (extChartAt I8 p p)) =
    curvatureOn (metricIn I8 p) (range I8) (extChartAt I8 p p) := by
  have h := connection hk p
  have h₀ := h.self_of_nhdsWithin (mem_range_self _)
  unfold curvatureOn
  exact congrArg₂ curvatureForm h₀ (h.fderivWithin_eq (𝕜:=ℝ) h₀)

end Rescale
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem ricci (hr : RicciSign I8 M) :
    letI := bundle (M:=M) hk
    letI := distance M hk
    RicciSign I8 M := by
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
  change inner ℝ (operator I8 p u (k • e i)) (k • e i) =
    k^2 * inner ℝ ((letI := bundle (M:=M) hk; operator I8 p u) (e i)) (e i)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,← mul_assoc,← sq]
  dsimp only
  rw [operator_eq,operator_eq,curvature hk p]

end Rescale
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

omit H in
theorem raw_vector (p : M) :
    k^2 • (letI := bundle (M:=M) hk; height8.raw p) = height8.raw p := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, height8.raw_inner]
  letI := bundle (M:=M) hk
  exact height8.raw_inner p v

omit H in
theorem inverse_speed (p : M) :
    (letI := bundle (M:=M) hk; ‖height8.raw p‖⁻¹) = k * ‖height8.raw p‖⁻¹ := by
  let w := (letI := bundle (M:=M) hk; height8.raw p)
  have hw : k^2 • w = height8.raw p := raw_vector hk p
  have hs : (letI := bundle (M:=M) hk; ‖height8.raw p‖) = k * ‖w‖ :=
    speed hk w
  rw [hs,← hw,norm_smul,Real.norm_of_nonneg (sq_nonneg k),sq,mul_assoc,
    _root_.mul_inv_rev k (k * ‖w‖), mul_comm _ k⁻¹, mul_inv_cancel_left₀ hk.ne']

end Rescale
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

/-- 用高度函数写成不涉及单位标架的边界条件。 -/
def wall (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    (k : ℝ) : Prop :=
  ∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
    height8.h (coframe I8 (x:M) v) = 0 →
    k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))

theorem wall_iff : wall M k ↔ (height8.boundaryForm M).lower k := by
  constructor
  · intro h x u
    exact h x u ((height8.tangent_iff x _).mp u.property)
  · intro h x v hv
    exact h x ⟨v,(height8.tangent_iff x v).mpr hv⟩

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
end BoundaryArea.Eight
end
end

/-! ## AreaEight -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维边界面积上界与等号刚性，允许任意正下界 k。 -/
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
namespace Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    {k : ℝ} (hk : 0 < k)

variable {Y Z : Type*} [MetricSpace Z] [MetricSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Y] [BorelSpace Y]

theorem area_scale (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y) (m : ℕ) (s : Set Z) :
    μH[(m:ℝ)] (e '' s) = ENNReal.ofReal k ^ m * μH[(m:ℝ)] s := by
  let K : ℝ≥0 := ⟨k,hk.le⟩
  have hn : K ≠ 0 := (show 0 < K from hk).ne'
  have hf : LipschitzWith K e := lipschitzWith_iff_dist_le_mul.mpr (fun x y => (he x y).le)
  have hg : AntilipschitzWith K⁻¹ e := by
    refine antilipschitzWith_iff_le_mul_dist.mpr fun x y => ?_
    rw [NNReal.coe_inv, he]
    change _ ≤ k⁻¹ * (k * dist x y)
    rw [inv_mul_cancel_left₀ hk.ne']
  have hl := hf.hausdorffMeasure_image_le (Nat.cast_nonneg m) s
  have hu := hg.le_hausdorffMeasure_image (Nat.cast_nonneg m) s
  rw [ENNReal.rpow_natCast] at hl
  rw [ENNReal.coe_inv hn,ENNReal.rpow_natCast] at hu
  have H : μH[(m:ℝ)] (e '' s) = (K : ℝ≥0∞)^m * μH[(m:ℝ)] s := by
    refine le_antisymm hl ?_
    calc
      _ ≤ (K : ℝ≥0∞)^m * ((K : ℝ≥0∞)⁻¹^m * μH[(m:ℝ)] (e '' s)) := by gcongr
      _ = _ := by
        rw [← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hn)
          ENNReal.coe_ne_top,one_pow,one_mul]
  rw [H, show ENNReal.ofReal k = (K : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hk.le]

theorem recover (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y) (O S : Set Z)
    (h : let A := μH[(7:ℝ)] (e '' S)
         let U := μH[(7:ℝ)] (sphere (0:Space 8) 1)
         A ≤ U ∧ U < ⊤ ∧ (A = U ↔ RoundAt (e '' O) (0:Space 8) 1)) :
    let A := μH[(7:ℝ)] S
    let U := μH[(7:ℝ)] (sphere (0:Space 8) 1)
    ENNReal.ofReal k ^ 7 * A ≤ U ∧ U < ⊤ ∧
      (ENNReal.ofReal k ^ 7 * A = U ↔ RoundAt O (0:Space 8) (1/k)) := by
  have ha := area_scale e hk he 7 S
  norm_num only [Nat.cast_ofNat] at ha
  dsimp only at h ⊢
  rw [← ha,← round_scale (c:=(0:Space 8)) e hk he]
  exact h

end Rescale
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [Nonempty ((I8).boundary M)]
    {k : ℝ}

def scaledSpectrum (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    {k : ℝ} (hk : 0 < k) : Prop :=
  letI := Rescale.distance M hk
  wallSpectrum M

/-- 八维正下界的原尺度面积比较与等号刚性。面积用七维 Hausdorff 测度。 -/
theorem area_rigidity8 (hk : 0 < k) (hspec : scaledSpectrum M hk) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(7:ℝ)] ((I8).boundary M)
    let S := μH[(7:ℝ)] (sphere (0:Space 8) 1)
    ENNReal.ofReal k ^ 7 * A ≤ S ∧ S < ⊤ ∧
      (ENNReal.ofReal k ^ 7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  refine @Rescale.recover k M M d (Rescale.distance M hk) _ inferInstance _ inferInstance
    (Equiv.refl M) hk (fun _ _ => rfl) ((I8).interior M) ((I8).boundary M) ?_
  rw [Equiv.coe_refl, image_id, image_id]
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  have h₁ := Rescale.ricci hk hr
  have h₂ := Rescale.lower hk (wall_iff.mpr hc)
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact unit_area_rigidity8 (M:=M) hspec h₁ (wall_iff.mp h₂)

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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [Nonempty ((I8).boundary M)]
    {k : ℝ}


local instance smoothTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance smoothThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

/-- 光滑流形与光滑黎曼度量的专门版本。 -/
theorem smooth_area8 (hk : 0 < k) (hspec : scaledSpectrum M hk) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(7:ℝ)] ((I8).boundary M)
    let S := μH[(7:ℝ)] (sphere (0:Space 8) 1)
    ENNReal.ofReal k ^ 7 * A ≤ S ∧ S < ⊤ ∧
      (ENNReal.ofReal k ^ 7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) :=
  area_rigidity8 hk hspec hr hc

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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [Nonempty ((I8).boundary M)]
    {k : ℝ}

/-- 两边采用相同正归一化常数的实数面积版本。 -/
theorem area_real8 (hk : 0 < k) (hspec : scaledSpectrum M hk) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) {q : ℝ} (hq : 0 < q) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := q * (μH[(7:ℝ)] ((I8).boundary M)).toReal
    let S := q * (μH[(7:ℝ)] (sphere (0:Space 8) 1)).toReal
    k^7 * A ≤ S ∧ (k^7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨hu,hf,he⟩ := area_rigidity8 hk hspec hr hc
  have h₁ := ENNReal.toReal_mono hf.ne hu
  have h₂ := (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hf.ne hu) hf.ne).trans he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hk.le] at h₁ h₂
  dsimp only
  rw [mul_left_comm (k^7) q,mul_le_mul_iff_right₀ hq,mul_right_inj' hq.ne']
  exact ⟨h₁,h₂⟩

end BoundaryArea.Eight
end
end

/-! ## SurfaceDensity -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 统一七维面积的归一化及正则参数片上的 Gram 行列式公式。 -/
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
abbrev flat : Measure (Space 7) := μH[(finrank ℝ (Space 7) : ℝ)]
def factor : ℝ≥0 := Measure.addHaarScalarFactor volume flat

theorem factor_pos : 0 < factor := by
  unfold factor flat
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume flat

theorem euclidean : (volume : Measure (Space 7)) = factor • μH[(7:ℝ)] := by
  have h : (volume : Measure (Space 7)) = factor • flat := by
    unfold factor flat
    exact Measure.isAddLeftInvariant_eq_smul volume flat
  simpa only [flat,show finrank ℝ (Space 7) = 7 by simp [Space],Nat.cast_ofNat] using h

def mass (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measure X := factor • μH[(7:ℝ)]

def density (A : Mat 7) : ℝ := Real.sqrt A.det

theorem jacobian {A : Mat 7} (L : Space 7 →L[ℝ] Space 7)
    (h : ∀ i j, A i j = inner ℝ (L (axis i)) (L (axis j))) :
    density A = |L.det| := by
  let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 7))
    (PiLp.basisFun 2 ℝ (Fin 7)) L.toLinearMap
  have he : A = Dᵀ * D := Matrix.ext fun i j => (h i j).trans (axis_gram L i j)
  rw [density,he,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  exact congrArg abs (LinearMap.det_toMatrix _ _)

theorem source_chart (x : Space 7) : OrthogonalChart id x := by
  refine ⟨continuousAt_id,fun K hk => ⟨univ,univ_mem,?_⟩⟩
  intro y _ z _
  have h := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=z)) (show 1 ≤ (K:ℝ) from hk.le)
  exact ⟨h,h⟩

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
def Frames (j : Space 7 → X) (U : Set (Space 7)) (g : Space 7 → Mat 7) : Prop :=
  ∀ x ∈ U, ∃ (Q : OpenPartialHomeomorph X (Space 7)) (L : Space 7 →L[ℝ] Space 7),
    j x ∈ Q.source ∧ OrthogonalChart Q (j x) ∧ HasStrictFDerivAt (Q ∘ j) L x ∧
      ∀ i l, g x i l = inner ℝ (L (axis i)) (L (axis l))

theorem coordinates {x : Space 7} {w : ℝ} (h : Frames j U g) (hx : x ∈ U)
    (hw : density (g x) = w) (hp : 0 < w) :
    Nonempty (MetricVolume.Charts (Space 7) j x w) := by
  obtain ⟨Q,L,hq,ho,hd,he⟩ := h x hx
  have h₁ : |L.det| = w := (jacobian L he).symm.trans hw
  have h₂ : LinearMap.det L.toLinearMap ≠ 0 := abs_pos.mp (h₁.symm ▸ hp : 0 < |L.det|)
  let T := (LinearMap.equivOfDetNeZero L.toLinearMap h₂).toContinuousLinearEquiv
  exact ⟨OpenPartialHomeomorph.refl _,Q,T,mem_univ x,hq,source_chart x,ho,hd,h₁⟩

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
variable [MeasurableSpace X] [BorelSpace X]

theorem parametrized (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hp : ∀ x ∈ U, 0 < (g x).det) (h : Frames j U g) :
    ∃ F : Space 7 → X, EqOn F j U ∧
      RegularMap (Space 7) F (U.indicator fun x => density (g x)) U := by
  classical
  let F := U.piecewise j (fun _ => j 0)
  let w := U.indicator (fun x => density (g x))
  have hf : EqOn F j U := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hc := hj.congr hf
  have h₀ : ∀ x ∈ U, 0 < w x := fun x hx => by
    rw [show w x = density (g x) from indicator_of_mem hx _]
    exact Real.sqrt_pos.mpr (hp x hx)
  have h₁ : Frames F U g := by
    intro x hx
    obtain ⟨Q,L,hq,hn,hd,he⟩ := h x hx
    refine ⟨Q,L,by rwa [hf hx],by rwa [hf hx],hd.congr_of_eventuallyEq ?_,he⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Function.comp_apply,hf hy]
  have h₂ : ∀ x ∈ U, Nonempty (MetricVolume.Charts (Space 7) F x (w x)) :=
    fun x hx => coordinates h₁ hx (indicator_of_mem hx (fun z => density (g z))).symm (h₀ x hx)
  refine ⟨F,hf,ho,fun x hx => indicator_of_notMem hx _,h₀,⟨j 0,?_⟩,
    weight_of_charts ho hc h₀ h₂,hc,?_,h₂⟩
  · intro x hx
    simp [F,hx]
  · intro a ha b hb h'
    rw [hf ha,hf hb] at h'
    exact hi ha hb h'

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem integral (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hp : ∀ x ∈ U, 0 < (g x).det) (h : Frames j U g) :
    mass X (j '' U) = ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (g x).det) ∂volume := by
  obtain ⟨F,hf,d⟩ := parametrized ho hj hi hp h
  have he := d.differential.change.image (m:=7) (by simp [Space]) d.mx d.mw.ennreal_ofReal
  have ha := congrArg (fun μ : Measure X => μ univ) he
  dsimp only at ha
  rw [Measure.restrict_apply_univ,Measure.map_apply d.mx MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at ha
  have h₁ : (fun x => ENNReal.ofReal (U.indicator (fun y => density (g y)) x)) =
      U.indicator (fun y => ENNReal.ofReal (Real.sqrt (g y).det)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx,density]
    · simp [hx]
  change μH[(7:ℝ)] (F '' U) = ∫⁻ x, ENNReal.ofReal (U.indicator (fun y => density (g y)) x)
      ∂μH[(7:ℝ)] at ha
  rw [h₁,lintegral_indicator ho.measurableSet,Set.EqOn.image_eq hf] at ha
  rw [mass,Measure.smul_apply,ha,euclidean,Measure.restrict_smul,lintegral_smul_measure]

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
theorem sphere_coordinates (x : Dir) :
    ∃ (P : OpenPartialHomeomorph Dir (Space 7)) (T : Space 8 →L[ℝ] Space 7),
      x ∈ P.source ∧ OrthogonalChart P x ∧ ∀ y : Dir, P y = T (y:Space 8) := by
  haveI := dim_eight
  let L : Plane x ≃ₗᵢ[ℝ] Space 7 :=
    ((stdOrthonormalBasis ℝ (Plane x)).reindex (finCongr (plane_dim (m:=7) x))).repr
  let f := L ∘ Angle.drop x
  have ho : OrthogonalChart f x := by
    refine ⟨L.continuous.continuousAt.comp (cap_orthogonal x).1,fun K hK => ?_⟩
    obtain ⟨U,hU,hu⟩ := (cap_orthogonal x).2 K hK
    refine ⟨U,hU,fun y hy z hz => ?_⟩
    simpa only [f,Function.comp_apply,L.isometry.dist_eq] using hu y hy z hz
  have hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) := by
    intro U hU
    rw [show f = L ∘ Angle.drop x from rfl,image_comp]
    exact L.toHomeomorph.isOpenMap.image_mem_nhds (drop_open_at x U hU)
  obtain ⟨P,hx,hP⟩ := orthogonal_local ho hop
  let H : Space 8 →L[ℝ] Space 8 :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ (x:Space 8)).smulRight (x:Space 8)
  let T := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Plane x).orthogonalProjection.comp H)
  refine ⟨P,T,hx,by rw [hP]; exact ho,?_⟩
  intro y
  have he : H y = (Angle.drop x y : Space 8) := by
    change (y:Space 8) - inner ℝ (x:Space 8) (y:Space 8) • (x:Space 8) =
        (y:Space 8) - inner ℝ (y:Space 8) (x:Space 8) • (x:Space 8)
    rw [real_inner_comm]
  rw [hP]
  change L (Angle.drop x y) = L ((Plane x).orthogonalProjection (H y))
  rw [he,Submodule.orthogonalProjection_mem_subspace_eq_self]

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
def gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Space 7 → V) : Mat 7 :=
  fun i l => inner ℝ (D (axis i)) (D (axis l))

theorem subtype_orth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set Y} (x : S) :
    OrthogonalChart (fun y : S => (y:Y)) x := by
  refine ⟨continuous_subtype_val.continuousAt,fun K hk => ⟨univ,univ_mem,?_⟩⟩
  intro y _ z _
  have h := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=z)) (show 1 ≤ (K:ℝ) from hk.le)
  exact ⟨h,h⟩

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
/-- 球面上任意无重叠正则参数片的密度。 -/
theorem sphere_density {j : Space 7 → Dir} {A : Space 7 → Space 7 →L[ℝ] Space 8}
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (fun z => (j z:Space 8)) (A x) x)
    (hp : ∀ x ∈ U, 0 < (gram (A x)).det) :
    mass Dir (j '' U) = ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (gram (A x)).det) ∂volume := by
  apply integral (g:=fun x => gram (A x)) ho hj hi hp
  intro x hx
  obtain ⟨P,T,hs,hq,he⟩ := sphere_coordinates (j x)
  have h : HasStrictFDerivAt (P ∘ j) (T.comp (A x)) x := by
    apply (T.hasStrictFDerivAt.comp x (hd x hx)).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (he (j z)).symm
  refine ⟨P,T.comp (A x),hs,hq,h,fun i l => ?_⟩
  exact chart_inner (subtype_orth (j x)) hq (a:=j) (z:=x) rfl
    (hj.continuousAt (ho.mem_nhds hx)) (hd x hx).hasFDerivAt h.hasFDerivAt _ _

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
theorem factor_real (S : Set X) [MeasurableSpace X] [BorelSpace X] :
    (mass X S).toReal = (factor:ℝ) * (μH[(7:ℝ)] S).toReal := by
  rw [mass,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul]
  rfl

theorem scale {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace X] [BorelSpace X] {k : ℝ} (hk : 0 < k)
    (e : X ≃ Y) (he : ∀ x y, dist (e x) (e y) = k * dist x y) (S : Set X) :
    mass Y (e '' S) = ENNReal.ofReal k ^ 7 * mass X S := by
  have h := Rescale.area_scale e hk he 7 S
  norm_num only [Nat.cast_ofNat] at h
  rw [mass,mass,Measure.smul_apply,Measure.smul_apply,h,ENNReal.smul_def,
    ENNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem scale_gram {B : Mat 7} {k : ℝ} (hk : 0 < k) :
    Real.sqrt (k^2 • B).det = k^7 * Real.sqrt B.det := by
  rw [Matrix.det_smul,Fintype.card_fin]
  rw [show (k^2)^7 = (k^7)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end Density
end BoundaryArea.Eight
end
end

/-! ## BoundaryDensity -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 任意正下界下的正则边界参数片面积公式。 -/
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 7)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 7 → (I8).boundary M} {A : Space 7 → Space 7 →L[ℝ] Space 8}
/-- 在参数片中，利用中心图把各列搬回真实切空间后求 Gram 矩阵。 -/
def wallGram (p : (I8).boundary M) (B : Space 7 →L[ℝ] Space 8) : Mat 7 :=
  gram (fun v => (coframe I8 (p:M)).symm (B v))

theorem wall_unit_density [MeasurableSpace M] [BorelSpace M]
    (hc : (height8.boundaryForm M).lower 1)
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (rawChart (j x) ∘ j) (A x) x)
    (hp : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det) :
    mass ((I8).boundary M) (j '' U) =
      ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (wallGram (j x) (A x)).det) ∂volume := by
  apply integral (g:=fun x => wallGram (j x) (A x)) ho hj hi hp
  intro x hx
  have hf := hj.continuousAt (ho.mem_nhds hx)
  obtain ⟨L,hl,he⟩ := model_orth hc referenceDir (j x)
  obtain ⟨P,hs,hq,T,ht⟩ := target_coordinates hc referenceDir (j x)
  have h : HasStrictFDerivAt (P ∘ j) (T.comp (A x)) x := by
    apply (T.hasStrictFDerivAt.comp x (hd x hx)).congr_of_eventuallyEq
    filter_upwards [hf.eventually ht] with z hz
    exact hz.symm
  have h' : HasFDerivAt ((L ∘ rawChart (j x)) ∘ j)
      (L.toContinuousLinearMap.comp (A x)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp x (hd x hx).hasFDerivAt
  refine ⟨P,T.comp (A x),hs,hq,h,fun i l => ?_⟩
  exact (he _ _).trans (chart_inner hl hq rfl hf h' h.hasFDerivAt (axis i) (axis l))

end Density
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
theorem mass_image [MeasurableSpace X] [BorelSpace X] (S : Set X) (A : Set S) :
    mass S A = mass X (Subtype.val '' A) := by
  have h : Isometry (Subtype.val : S → X) := fun _ _ => rfl
  rw [mass,mass,Measure.smul_apply,Measure.smul_apply,
    h.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 7))]

end Density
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 7)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 7 → (I8).boundary M} {A : Space 7 → Space 7 →L[ℝ] Space 8}
omit H [CompactSpace M] [IsRiemannianManifold I8 M] in
theorem wall_scale (hk : 0 < k) (x : (I8).boundary M) (B : Space 7 →L[ℝ] Space 8) :
    (letI := bundle (M:=M) hk; letI := distance M hk; wallGram x B) =
      k^2 • wallGram x B := by
  ext i l
  rfl

omit H [CompactSpace M] [IsRiemannianManifold I8 M] [IsManifold I8 3 M] G in
theorem mass_scale [MeasurableSpace M] [BorelSpace M] (hk : 0 < k)
    (S : Set ((I8).boundary M)) :
    (letI := distance M hk; mass ((I8).boundary M) S) =
      ENNReal.ofReal k ^ 7 * mass ((I8).boundary M) S := by
  rw [mass_image ((I8).boundary M) S]
  have hd := @scale M d M (distance M hk) _ inferInstance _ inferInstance k hk
    (Equiv.refl M) (fun _ _ => rfl) (Subtype.val '' S)
  rw [Equiv.coe_refl,image_id] at hd
  refine Eq.trans ?_ hd
  letI := distance M hk
  exact mass_image _ S

end Density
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 7)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 7 → (I8).boundary M} {A : Space 7 → Space 7 →L[ℝ] Space 8}
/-- 对每个有正定拉回度量、无重叠的光滑边界参数片，得到黎曼面积公式。 -/
theorem wall_density [MeasurableSpace M] [BorelSpace M]
    (hk : 0 < k) (hc : (height8.boundaryForm M).lower k)
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (rawChart (j x) ∘ j) (A x) x)
    (hp : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det) :
    mass ((I8).boundary M) (j '' U) =
      ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (wallGram (j x) (A x)).det) ∂volume := by
  have hs := Rescale.smooth (M:=M) hk
  have hm := Rescale.riemannian (M:=M) hk
  have h₂ := Rescale.lower hk (wall_iff.mpr hc)
  have hn : ENNReal.ofReal k ^ 7 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hk).ne'
  have hf : ENNReal.ofReal k ^ 7 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.mul_right_inj hn hf).mp
  rw [← mass_scale hk,← lintegral_const_mul' _ _ hf]
  have h₃ := wall_scale (M:=M) hk
  have h₄ : ∀ x ∈ U, 0 < (k^2 • wallGram (j x) (A x)).det := by
    intro x hx
    rw [Matrix.det_smul]
    exact mul_pos (by positivity) (hp x hx)
  letI := bundle (M:=M) hk
  letI := distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hm
  have h₅ : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det := by
    intro x hx
    rw [h₃]
    exact h₄ x hx
  refine (wall_unit_density (wall_iff.mp h₂) ho hj hi hd h₅).trans ?_
  apply lintegral_congr
  intro x
  rw [h₃,scale_gram hk,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hk.le]

end Density
end BoundaryArea.Eight
end
end

/-! ## RiemannianAreaEight -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维黎曼边界面积猜想。主入口为 smooth_boundary_area8 和 riemannian_area8。 -/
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 7)} {j : Space 7 → X}
    {g : Space 7 → Mat 7}
/-- 以单位正交标架的 Lebesgue 测度为标准，定义七维面积。 -/
def area (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : ℝ :=
  (mass X univ).toReal

theorem area_eq {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (S : Set Y) :
    area S = (factor:ℝ) * (μH[(7:ℝ)] S).toReal := by
  have h := subspace_area S 7
  norm_num only [Nat.cast_ofNat] at h
  rw [area,factor_real,h]

end Density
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [Nonempty ((I8).boundary M)]
    {k : ℝ}

/-- 八维黎曼面积比较与刚性。两边的七维面积均使用正交坐标中的 Lebesgue 归一化。 -/
theorem riemannian_area8 (hk : 0 < k) (hspec : scaledSpectrum M hk) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  dsimp only
  rw [Density.area_eq,Density.area_eq]
  exact area_real8 hk hspec hr hc (q:=Density.factor) Density.factor_pos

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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [Nonempty ((I8).boundary M)]
    {k : ℝ}


local instance densitySmoothTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance densitySmoothThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

/-- 光滑八维流形的边界面积定理及等号刚性。 -/
theorem smooth_boundary_area8 (hk : 0 < k) (hspec : scaledSpectrum M hk) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) :=
  riemannian_area8 hk hspec hr hc

end BoundaryArea.Eight
end
end

/-! ## IntrinsicAreaEight -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维从光滑黎曼张量直接构造距离并推出面积比较及等号刚性。 -/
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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
/-- 在连通扩展度量空间上，每两个点的扩展距离都有限。 -/
theorem connected_distance_finite {X : Type*} [EMetricSpace X] [ConnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  let S := EMetric.ball y ⊤
  have h : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,EMetric.isOpen_ball⟩
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    refine mem_of_superset (EMetric.ball_mem_nhds a (by simp : (0:ℝ≥0∞) < ⊤)) ?_
    intro b hb h'
    have hab : edist a b < ⊤ := by rw [edist_comm]; exact EMetric.mem_ball.mp hb
    exact ha (EMetric.mem_ball.mpr ((edist_triangle a b y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hab,EMetric.mem_ball.mp h'⟩)))
  have hu : S = univ := h.eq_univ ⟨y,by simp [S]⟩
  have hx : x ∈ S := by rw [hu]; exact mem_univ x
  exact (EMetric.mem_ball.mp hx).ne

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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
/-- 在原来的流形拓扑上构造黎曼距离。 -/
def intrinsicMetric (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)] :
    MetricSpace M := by
  letI : IsContinuousRiemannianBundle (Space 8) (fun y : M => TangentSpace I8 y) := by
    obtain ⟨g,hg,he⟩ := H.exists_contMDiff
    exact ⟨g,hg.continuous,he⟩
  letI := EmetricSpace.ofRiemannianMetric I8 M
  exact EMetricSpace.toMetricSpace (fun x y : M => connected_distance_finite x y)

theorem intrinsicMetric_riemannian :
    letI := intrinsicMetric M
    IsRiemannianManifold I8 M := by
  letI := intrinsicMetric M
  exact ⟨fun _ _ => rfl⟩

theorem intrinsicMetric_distance (x y : M) :
    (letI := intrinsicMetric M; edist x y) = riemannianEDist I8 x y := rfl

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
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
local instance intrinsicSmoothTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance intrinsicSmoothThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)


variable [Nonempty ((I8).boundary M)] {k : ℝ}
/-- 光滑八维流形的归约定理。度量空间和测度空间在结论内部构造，条件 scaledSpectrum 明列于签名中。 -/
theorem intrinsic_boundary_area8 (hk : 0 < k) :
    letI := intrinsicMetric M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    scaledSpectrum M hk → RicciSign I8 M → (height8.boundaryForm M).lower k →
      k^7 * A ≤ S ∧ (k^7 * A = S ↔ RoundAt ((I8).interior M) (0:Space 8) (1/k)) := by
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  exact fun hspec hr hc => smooth_boundary_area8 hk hspec hr hc

end BoundaryArea.Eight
end
end
