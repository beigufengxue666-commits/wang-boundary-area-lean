import BoundaryArea.ScaleCurvature

/-! 四维边界面积上界与等号刚性，允许任意正下界 k。 -/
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
    (h : let A := μH[(3:ℝ)] (e '' S)
         let U := μH[(3:ℝ)] (sphere (0:Space 4) 1)
         A ≤ U ∧ U < ⊤ ∧ (A = U ↔ RoundAt (e '' O) (0:Space 4) 1)) :
    let A := μH[(3:ℝ)] S
    let U := μH[(3:ℝ)] (sphere (0:Space 4) 1)
    ENNReal.ofReal k ^ 3 * A ≤ U ∧ U < ⊤ ∧
      (ENNReal.ofReal k ^ 3 * A = U ↔ RoundAt O (0:Space 4) (1/k)) := by
  have ha := area_scale e hk he 3 S
  norm_num only [Nat.cast_ofNat] at ha
  dsimp only at h ⊢
  rw [← ha,← round_scale (c:=(0:Space 4)) e hk he]
  exact h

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
open Rescale
variable {M : Type*} [d : MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [G : RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [H : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [CompactSpace M] [Nonempty ((I4).boundary M)]
    {k : ℝ}

/-- 四维正下界的原尺度面积比较与等号刚性。面积用三维 Hausdorff 测度。 -/
theorem area_rigidity4 (hk : 0 < k) (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(3:ℝ)] ((I4).boundary M)
    let S := μH[(3:ℝ)] (sphere (0:Space 4) 1)
    ENNReal.ofReal k ^ 3 * A ≤ S ∧ S < ⊤ ∧
      (ENNReal.ofReal k ^ 3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  refine @Rescale.recover k M M d (Rescale.distance M hk) _ inferInstance _ inferInstance
    (Equiv.refl M) hk (fun _ _ => rfl) ((I4).interior M) ((I4).boundary M) ?_
  rw [Equiv.coe_refl, image_id, image_id]
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  have h₁ := Rescale.ricci hk hr
  have h₂ := Rescale.lower hk (wall_iff.mpr hc)
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y) := hs
  letI : IsRiemannianManifold I4 M := hi
  exact unit_area_rigidity4 (M:=M) h₁ (wall_iff.mp h₂)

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


local instance smoothTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

local instance smoothThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=H) (by exact ENat.LEInfty.out)

/-- 光滑流形与光滑黎曼度量的专门版本。 -/
theorem smooth_area4 (hk : 0 < k) (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower k) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := μH[(3:ℝ)] ((I4).boundary M)
    let S := μH[(3:ℝ)] (sphere (0:Space 4) 1)
    ENNReal.ofReal k ^ 3 * A ≤ S ∧ S < ⊤ ∧
      (ENNReal.ofReal k ^ 3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) :=
  area_rigidity4 hk hr hc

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

/-- 两边采用相同正归一化常数的实数面积版本。 -/
theorem area_real4 (hk : 0 < k) (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower k) {q : ℝ} (hq : 0 < q) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let A := q * (μH[(3:ℝ)] ((I4).boundary M)).toReal
    let S := q * (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    k^3 * A ≤ S ∧ (k^3 * A = S ↔ RoundAt ((I4).interior M) (0:Space 4) (1/k)) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨hu,hf,he⟩ := area_rigidity4 hk hr hc
  have h₁ := ENNReal.toReal_mono hf.ne hu
  have h₂ := (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hf.ne hu) hf.ne).trans he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hk.le] at h₁ h₂
  dsimp only
  rw [mul_left_comm (k^3) q,mul_le_mul_iff_right₀ hq,mul_right_inj' hq.ne']
  exact ⟨h₁,h₂⟩

end BoundaryArea.Four
end
