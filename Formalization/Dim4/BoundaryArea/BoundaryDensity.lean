import BoundaryArea.SurfaceDensity

/-! 任意正下界下的正则边界参数片面积公式。 -/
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
    [IsRiemannianManifold I4 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 3)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 3 → (I4).boundary M} {A : Space 3 → Space 3 →L[ℝ] Space 4}
/-- 在参数片中，利用中心图把各列搬回真实切空间后求 Gram 矩阵。 -/
def wallGram (p : (I4).boundary M) (B : Space 3 →L[ℝ] Space 4) : Mat 3 :=
  gram (fun v => (coframe I4 (p:M)).symm (B v))

theorem wall_unit_density [MeasurableSpace M] [BorelSpace M]
    (hc : (height4.boundaryForm M).lower 1)
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (rawChart (j x) ∘ j) (A x) x)
    (hp : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det) :
    mass ((I4).boundary M) (j '' U) =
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
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
theorem mass_image [MeasurableSpace X] [BorelSpace X] (S : Set X) (A : Set S) :
    mass S A = mass X (Subtype.val '' A) := by
  have h : Isometry (Subtype.val : S → X) := fun _ _ => rfl
  rw [mass,mass,Measure.smul_apply,Measure.smul_apply,
    h.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 3))]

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
    [IsRiemannianManifold I4 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 3)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 3 → (I4).boundary M} {A : Space 3 → Space 3 →L[ℝ] Space 4}
omit H [CompactSpace M] [IsRiemannianManifold I4 M] in
theorem wall_scale (hk : 0 < k) (x : (I4).boundary M) (B : Space 3 →L[ℝ] Space 4) :
    (letI := bundle (M:=M) hk; letI := distance M hk; wallGram x B) =
      k^2 • wallGram x B := by
  ext i l
  rfl

omit H [CompactSpace M] [IsRiemannianManifold I4 M] [IsManifold I4 3 M] G in
theorem mass_scale [MeasurableSpace M] [BorelSpace M] (hk : 0 < k)
    (S : Set ((I4).boundary M)) :
    (letI := distance M hk; mass ((I4).boundary M) S) =
      ENNReal.ofReal k ^ 3 * mass ((I4).boundary M) S := by
  rw [mass_image ((I4).boundary M) S]
  have hd := @scale M d M (distance M hk) _ inferInstance _ inferInstance k hk
    (Equiv.refl M) (fun _ _ => rfl) (Subtype.val '' S)
  rw [Equiv.coe_refl,image_id] at hd
  refine Eq.trans ?_ hd
  letI := distance M hk
  exact mass_image _ S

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
    [IsRiemannianManifold I4 M] [CompactSpace M] 
    {k : ℝ} {U : Set (Space 3)}


namespace Density
open ExitProjection MetricVolume ExitCoordinates
variable {j : Space 3 → (I4).boundary M} {A : Space 3 → Space 3 →L[ℝ] Space 4}
/-- 对每个有正定拉回度量、无重叠的光滑边界参数片，得到黎曼面积公式。 -/
theorem wall_density [MeasurableSpace M] [BorelSpace M]
    (hk : 0 < k) (hc : (height4.boundaryForm M).lower k)
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (rawChart (j x) ∘ j) (A x) x)
    (hp : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det) :
    mass ((I4).boundary M) (j '' U) =
      ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (wallGram (j x) (A x)).det) ∂volume := by
  have hs := Rescale.smooth (M:=M) hk
  have hm := Rescale.riemannian (M:=M) hk
  have h₂ := Rescale.lower hk (wall_iff.mpr hc)
  have hn : ENNReal.ofReal k ^ 3 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hk).ne'
  have hf : ENNReal.ofReal k ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.mul_right_inj hn hf).mp
  rw [← mass_scale hk,← lintegral_const_mul' _ _ hf]
  have h₃ := wall_scale (M:=M) hk
  have h₄ : ∀ x ∈ U, 0 < (k^2 • wallGram (j x) (A x)).det := by
    intro x hx
    rw [Matrix.det_smul]
    exact mul_pos (by positivity) (hp x hx)
  letI := bundle (M:=M) hk
  letI := distance M hk
  letI : IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y) := hs
  letI : IsRiemannianManifold I4 M := hm
  have h₅ : ∀ x ∈ U, 0 < (wallGram (j x) (A x)).det := by
    intro x hx
    rw [h₃]
    exact h₄ x hx
  refine (wall_unit_density (wall_iff.mp h₂) ho hj hi hd h₅).trans ?_
  apply lintegral_congr
  intro x
  rw [h₃,scale_gram hk,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hk.le]

end Density
end BoundaryArea.Four
end
