import BoundaryArea.BoundaryDensity

/-! 四维黎曼边界面积猜想。主入口为 smooth_boundary_area4 和 riemannian_area4。 -/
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
/-- 以单位正交标架的 Lebesgue 测度为标准，定义三维面积。 -/
def area (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : ℝ :=
  (mass X univ).toReal

theorem area_eq {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (S : Set Y) :
    area S = (factor:ℝ) * (μH[(3:ℝ)] S).toReal := by
  have h := subspace_area S 3
  norm_num only [Nat.cast_ofNat] at h
  rw [area,factor_real,h]

end Density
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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [CompactSpace M] [Nonempty ((I4).boundary M)]
    {k : ℝ}

/-- 四维黎曼面积比较与刚性。两边的三维面积均使用正交坐标中的 Lebesgue 归一化。 -/
theorem riemannian_area4 (hk : 0 < k) (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    k^3 * A ≤ S ∧ (k^3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  dsimp only
  rw [Density.area_eq,Density.area_eq]
  exact area_real4 hk hr hc (q:=Density.factor) Density.factor_pos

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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 ∞ M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 ∞ (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [CompactSpace M] [Nonempty ((I4).boundary M)]
    {k : ℝ}


local instance densitySmoothTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance densitySmoothThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

/-- 光滑四维流形的边界面积定理及等号刚性。 -/
theorem smooth_boundary_area4 (hk : 0 < k) (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := Density.area ((I4).boundary M)
    let S := Density.area (sphere (0:Space 4) 1)
    k^3 * A ≤ S ∧ (k^3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) :=
  riemannian_area4 hk hr hc

end BoundaryArea.Four
end
