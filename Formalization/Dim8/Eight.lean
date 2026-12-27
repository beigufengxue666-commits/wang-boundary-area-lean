import Eight.IntrinsicC4
import Eight.Fourth
import Eight.KernelRegular
import Eight.SurfaceIntegral
import Eight.InteriorParts
import Eight.Analytic
import Eight.DensityFormula
import Eight.HalfDiv

/-!
八维边界面积上界及等号刚性。最终入口 boundary_area 位于文末。前六个辅助定理保留中间归约，便于单独调用。

-/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

namespace BoundaryArea.Explicit
open LC Intrinsic Eight
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [H : IsContMDiffRiemannianBundle I8 ∞ (Space 8) (fun y : M => TangentSpace I8 y)]
    [Nonempty ((I8).boundary M)]

-- 这两条局部实例都从 H 推出。
local instance two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

theorem boundary_area_of_spectrum {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledSpectrum M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  letI := intrinsicMetric M
  exact fun hspec hc => h hspec hr ((Rescale.wall_iff (M:=M) (k:=k)).mp hc)

/-- 分部积分与齐次 Neumann 拉普拉斯像稠密性蕴含八维面积比较及取等分类。 -/
theorem boundary_area_of_neumann {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledProblem M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  intro hn hc
  have hh := (Rescale.wall_iff (M:=M) (k:=k)).mp hc
  exact h (spectrum_of_problem hk hr hh hn) hr hh

/-- 体积测度和两条体积分部积分公式由几何推出。尚需闭边界散度积分和齐次 Neumann 正交补条件。 -/
theorem boundary_area_of_canonical {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledCanonical M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  intro hn hc
  have hh := (Rescale.wall_iff (M:=M) (k:=k)).mp hc
  exact h (spectrum_of_canonical hk hr hh hn) hr hh

/-- 全部分部积分公式已由几何推出。额外条件为齐次 Neumann 像的正交补只含常数。 -/
theorem boundary_area_of_density {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledDensityTest M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  intro hn hc
  have hh := (Rescale.wall_iff (M:=M) (k:=k)).mp hc
  exact h (spectrum_of_density_test hk hr hh hn) hr hh

/-- 如果齐次 Neumann 像的正交补元素有满足齐次边界条件的正则代表元，则得到面积界和刚性。 -/
theorem boundary_area_of_regularity {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledRegularity M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  intro hn hc
  have hh := (Rescale.wall_iff (M:=M) (k:=k)).mp hc
  exact h (spectrum_of_regular hk hr hh hn) hr hh

/-- 仅需齐次 Neumann 像正交补的 C⁴ 正则性，无需假设代表元满足任何边界条件。 -/
theorem boundary_area_of_C4 {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    scaledC4 M hk →
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := intrinsic_boundary_area8 (M:=M) hk
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  intro hn hc
  have hh := (Rescale.wall_iff (M:=M) (k:=k)).mp hc
  exact h (spectrum_of_C4 hk hr hh hn) hr hh

/-- 光滑紧致连通带边八维流形的锐面积上界与闭球刚性。 -/
theorem boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I8 x, ∀ e : Fin 8 → TangentSpace I8 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I8 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I8).boundary M, ∀ v : TangentSpace I8 (x:M),
      height8.h (coframe I8 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height8.raw (x:M)‖⁻¹ * height8.h
        (gammaOn (metricIn I8 (x:M)) (range I8) (extChartAt I8 (x:M) (x:M))
          (coframe I8 (x:M) v) (coframe I8 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I8).boundary M)
    let S := Density.area (sphere (0:Space 8) 1)
    k^7 * A ≤ S ∧ (k^7 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 8) (1/k),
        ∀ x : M, x ∈ (I8).interior M ↔ (e x : Space 8) ∈ ball (0:Space 8) (1/k)) := by
  have h := boundary_area_of_C4 (M:=M) hk hr
  have hi := intrinsicMetric_riemannian (M:=M)
  letI := intrinsicMetric M
  letI : IsRiemannianManifold I8 M := hi
  exact h (scaledC4_of_metric hk)

end BoundaryArea.Explicit
end
