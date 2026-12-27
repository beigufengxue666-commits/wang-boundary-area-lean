import Five.Final

/-!
五维面积比较的展开形式。将 Ricci、边界下界和闭球刚性直接写开。
在项目根目录运行 lake env lean -DwarningAsError=true UseFive.lean。
-/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

namespace BoundaryArea.Explicit
open LC Intrinsic Five
local notation "I5" => modelWithCornersEuclideanHalfSpace 5
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 5) M]
    [IsManifold I5 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I5 y)]
    [H : IsContMDiffRiemannianBundle I5 ∞ (Space 5) (fun y : M => TangentSpace I5 y)]
    [Nonempty ((I5).boundary M)]

-- 这两条局部实例都从 H 推出。
local instance two : IsContMDiffRiemannianBundle I5 2 (Space 5)
    (fun y : M => TangentSpace I5 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I5 3 (Space 5)
    (fun y : M => TangentSpace I5 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

theorem boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I5 x, ∀ e : Fin 5 → TangentSpace I5 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I5 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I5).boundary M, ∀ v : TangentSpace I5 (x:M),
      height5.h (coframe I5 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height5.raw (x:M)‖⁻¹ * height5.h
        (gammaOn (metricIn I5 (x:M)) (range I5) (extChartAt I5 (x:M) (x:M))
          (coframe I5 (x:M) v) (coframe I5 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I5).boundary M)
    let S := Density.area (sphere (0:Space 5) 1)
    k^4 * A ≤ S ∧ (k^4 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 5) (1/k),
        ∀ x : M, x ∈ (I5).interior M ↔ (e x : Space 5) ∈ ball (0:Space 5) (1/k)) := by
  have h := intrinsic_boundary_area5 (M:=M) hk
  letI := intrinsicMetric M
  exact fun hc => h hr ((Rescale.wall_iff (M:=M) (k:=k)).mp hc)

end BoundaryArea.Explicit
end
