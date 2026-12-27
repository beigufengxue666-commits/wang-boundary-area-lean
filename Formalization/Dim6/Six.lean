import Six.Final

/-!
六维面积比较的展开形式。将 Ricci、边界下界和闭球刚性直接写开。
在项目根目录运行 lake env lean -DwarningAsError=true UseSix.lean。
-/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

namespace BoundaryArea.Explicit
open LC Intrinsic Six
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 6) M]
    [IsManifold I6 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [H : IsContMDiffRiemannianBundle I6 ∞ (Space 6) (fun y : M => TangentSpace I6 y)]
    [Nonempty ((I6).boundary M)]

-- 这两条局部实例都从 H 推出。
local instance two : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I6 3 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

theorem boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I6 x, ∀ e : Fin 6 → TangentSpace I6 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I6 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I6).boundary M, ∀ v : TangentSpace I6 (x:M),
      height6.h (coframe I6 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height6.raw (x:M)‖⁻¹ * height6.h
        (gammaOn (metricIn I6 (x:M)) (range I6) (extChartAt I6 (x:M) (x:M))
          (coframe I6 (x:M) v) (coframe I6 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I6).boundary M)
    let S := Density.area (sphere (0:Space 6) 1)
    k^5 * A ≤ S ∧ (k^5 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 6) (1/k),
        ∀ x : M, x ∈ (I6).interior M ↔ (e x : Space 6) ∈ ball (0:Space 6) (1/k)) := by
  have h := intrinsic_boundary_area6 (M:=M) hk
  letI := intrinsicMetric M
  exact fun hc => h hr ((Rescale.wall_iff (M:=M) (k:=k)).mp hc)

end BoundaryArea.Explicit
end
