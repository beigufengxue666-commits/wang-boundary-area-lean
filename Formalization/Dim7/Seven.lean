import Seven.Final

/-!
七维面积比较的展开形式。将 Ricci、边界下界和闭球刚性直接写开。
在项目根目录运行 lake env lean -DwarningAsError=true UseSeven.lean。
-/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

namespace BoundaryArea.Explicit
open LC Intrinsic Seven
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 7) M]
    [IsManifold I7 ∞ M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [H : IsContMDiffRiemannianBundle I7 ∞ (Space 7) (fun y : M => TangentSpace I7 y)]
    [Nonempty ((I7).boundary M)]

-- 这两条局部实例都从 H 推出。
local instance two : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out
local instance three : IsContMDiffRiemannianBundle I7 3 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) ENat.LEInfty.out

theorem boundary_area {k : ℝ} (hk : 0 < k)
    (hr : ∀ x : M, ∀ u : TangentSpace I7 x, ∀ e : Fin 7 → TangentSpace I7 x,
      Orthonormal ℝ e → 0 ≤ ∑ i, inner ℝ (operator I7 x u (e i)) (e i)) :
    letI := intrinsicMetric M
    (∀ x : (I7).boundary M, ∀ v : TangentSpace I7 (x:M),
      height7.h (coframe I7 (x:M) v) = 0 →
      k * ‖v‖^2 ≤ ‖height7.raw (x:M)‖⁻¹ * height7.h
        (gammaOn (metricIn I7 (x:M)) (range I7) (extChartAt I7 (x:M) (x:M))
          (coframe I7 (x:M) v) (coframe I7 (x:M) v))) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I7).boundary M)
    let S := Density.area (sphere (0:Space 7) 1)
    k^6 * A ≤ S ∧ (k^6 * A = S ↔
      ∃ e : M ≃ᵢ closedBall (0:Space 7) (1/k),
        ∀ x : M, x ∈ (I7).interior M ↔ (e x : Space 7) ∈ ball (0:Space 7) (1/k)) := by
  have h := intrinsic_boundary_area7 (M:=M) hk
  letI := intrinsicMetric M
  exact fun hc => h hr ((Rescale.wall_iff (M:=M) (k:=k)).mp hc)

end BoundaryArea.Explicit
end
