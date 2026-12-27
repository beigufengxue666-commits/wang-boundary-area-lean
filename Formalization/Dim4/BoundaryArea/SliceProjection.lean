import BoundaryArea.DepthCrossing

/-! 用单位球体积比较线性行列式。结合正交投影、角向 Jacobi 矩阵及横截角。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Four Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 4 → E} {N : E} {W J : Mat 3} {a k : ℝ}

theorem det_compare {A R : Space 3 →L[ℝ] Space 3} (h : ∀ v, ‖A v‖ ≤ ‖R v‖) :
    |A.det| ≤ |R.det| := by
  let s := ball (0:Space 3) 1
  let μ := (μH[(3:ℝ)] : Measure (Space 3))
  haveI : μ.IsAddHaarMeasure := by
    have hd : Module.finrank ℝ (Space 3) = 3 := by simp
    unfold μ
    have he : (3:ℝ) = (Module.finrank ℝ (Space 3) : ℝ) := by rw [hd];norm_num
    rw [he]
    infer_instance
  have ht : μ (A '' s) ≤ μ (R '' s) := by
    have he := MetricVolume.compare (m:=3) (g:=A) (f:=R) (s:=s) (K:=1)
      (fun x _ y _ => by simpa [dist_eq_norm,map_sub] using h (x-y))
    simpa using he
  rw [Measure.addHaar_image_continuousLinearMap μ A,
    Measure.addHaar_image_continuousLinearMap μ R] at ht
  have hm : μ s ≠ ⊤ := measure_ball_lt_top.ne
  have hp : (μ s).toReal > 0 :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:Space 3) one_pos).ne' hm
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at he
  exact le_of_mul_le_mul_right he hp

theorem det_scale {A R : Space 3 →L[ℝ] Space 3} (hk : 0 ≤ k)
    (h : ∀ v, k^2 * ‖A v‖^2 ≤ ‖R v‖^2) : k^3 * |A.det| ≤ |R.det| := by
  have hu (v : Space 3) : ‖(k • A) v‖ ≤ ‖R v‖ := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact h v
  have he := det_compare hu
  have hd : (k • A).det = k^3 * A.det := by
    change LinearMap.det (k • A.toLinearMap) = _
    rw [LinearMap.det_smul,show Module.finrank ℝ (Space 3) = 3 by simp]
  rwa [hd,abs_mul,abs_of_nonneg (pow_nonneg hk _)] at he

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Four Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 4 → E} {N : E} {W J : Mat 3} {a k : ℝ}

def projectMap (C : Fin 4 → E) (Z : Space 3 →L[ℝ] E) : Space 3 →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (Z v) (C i.succ))
      map_add' := by intro x y;ext i;simp [map_add,inner_add_left]
      map_smul' := by intro a x;ext i;simp [map_smul,real_inner_smul_left] }

theorem project_norm (hd : Module.finrank ℝ E = 4) (hc : Orthonormal ℝ C)
    (Z : Space 3 →L[ℝ] E) (hz : ∀ v, inner ℝ (Z v) (C 0) = 0) (v : Space 3) :
    ‖projectMap C Z v‖ ^ 2 = ‖Z v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← resolution hd hc (Z v),
    Fin.sum_univ_succ,hz,zero_mul,zero_add,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply,conj_trivial]
  rfl

theorem project_det (C : Fin 4 → E) (Z : Space 3 →L[ℝ] E) :
    (projectMap C Z).det = (columns C (Z ∘ axis)).det := by
  let e := PiLp.basisFun 2 ℝ (Fin 3)
  have he : LinearMap.toMatrix e e (projectMap C Z).toLinearMap = columns C (Z ∘ axis) := by
    ext i j
    simp [e,axis,columns,LinearMap.toMatrix_apply,projectMap]
  rw [← he,LinearMap.det_toMatrix]

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Four Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 4 → E} {N : E} {W J : Mat 3} {a k : ℝ}

theorem slice_projection [FiniteDimensional ℝ E] {R : Space 3 →L[ℝ] Space 3}
    (hd : Module.finrank ℝ E = 4) (hb : Orthonormal ℝ B) (hn : ‖N‖ = 1)
    (Z : Space 3 →L[ℝ] E) (hz : ∀ v, inner ℝ (Z v) N = 0)
    (ha : inner ℝ (B 0) N = a) (hw : Wᵀ * W = 1) (hp : 0 < a)
    (hj : ∀ i j : Fin 3, inner ℝ (Z (axis j)) (B i.succ) = (J * W) i j)
    (hJ : 0 ≤ J.det) (hk : 0 ≤ k) (hr : ∀ v, k^2 * ‖Z v‖^2 ≤ ‖R v‖^2) :
    k^3 * (J.det/a) ≤ |R.det| := by
  obtain ⟨e,he⟩ := complete_direction hn hd
  let C : Fin 4 → E := Fin.cons N e
  have h₀ : C 0 = N := Fin.cons_zero _ _
  have he' : Orthonormal ℝ C := he
  have h₁ : ∀ v, inner ℝ (Z v) (C 0) = 0 := by rw [h₀];exact hz
  let T := assemble (Z:=Z ∘ axis) hd hb he' (show inner ℝ (B 0) (C 0) = a by rw [h₀,ha])
    (fun j => h₁ (axis j)) hw hj
  have ht := T.blocks.det hp hJ
  have hv := abs_det_gram (A:=W) (D:=1) (by simpa)
  rw [det_one,abs_one] at hv
  rw [det_mul,abs_mul,det_transpose,hv,mul_one,← project_det] at ht
  rw [← ht]
  apply det_scale hk
  intro v
  rw [project_norm hd he' Z h₁]
  exact hr v

end ExitProjection
end BoundaryArea.LC
end
