import Eight.Contract
import BoundaryArea.ChartMetric
import BoundaryArea.Matrices
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Eight.Field

/-! 黎曼坐标体积密度的方向导数。 -/
noncomputable section
open Matrix
namespace BoundaryArea.Neumann
open LC Radial
variable {m : ℕ}

theorem det_variation {A : ℝ → Mat m} {s : ℝ} (R : Mat m)
    (h : MD A (R * A s + A s * Rᵀ) s)
    (hp : 0 < (A s).det) :
    HasDerivAt (fun t => Real.sqrt (A t).det) (R.trace * Real.sqrt (A s).det) s := by
  have hn := isUnit_iff_ne_zero.mpr hp.ne'
  let C := R + A s * Rᵀ * (A s)⁻¹
  have ht : C.trace = 2*R.trace := by
    unfold C
    rw [trace_add,trace_mul_comm,← Matrix.mul_assoc,nonsing_inv_mul _ hn,one_mul,
      trace_transpose,two_mul]
  have he : R * A s + A s * Rᵀ = C * A s := by
    unfold C
    rw [Matrix.add_mul,Matrix.mul_assoc (A s * Rᵀ),nonsing_inv_mul _ hn,mul_one]
  refine ((h.det_trace C he).sqrt hp.ne').congr_deriv ?_
  rw [ht]
  have hh : 0 < Real.sqrt (A s).det := Real.sqrt_pos.mpr hp
  apply (div_eq_iff (by positivity : (2:ℝ) * Real.sqrt (A s).det ≠ 0)).mpr
  rw [show R.trace * Real.sqrt (A s).det * (2 * Real.sqrt (A s).det) =
    2*R.trace*(Real.sqrt (A s).det)^2 by ring,Real.sq_sqrt hp.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Frame (Fin m) E) {g : E → Form E}

def gram (G : Form E) : Mat m := Matrix.of fun i j => G (p.e i) (p.e j)
def volumeDensity (g : E → Form E) (y : E) := Real.sqrt (gram p (g y)).det
def rows (L : E →L[ℝ] E) : Mat m := Matrix.of fun i j => p.a j (L (p.e i))

omit [FiniteDimensional ℝ E] in
theorem rows_trace (L : E →L[ℝ] E) : (rows p L).trace = p.tr L := by
  rw [Frame.value]
  rfl

omit [FiniteDimensional ℝ E] in
theorem rows_action (L : E →L[ℝ] E) (G : Form E) (i j) :
    (rows p L * gram p G + gram p G * (rows p L)ᵀ) i j =
      G (L (p.e i)) (p.e j) + G (p.e i) (L (p.e j)) := by
  conv_rhs =>
    rw [← p.expand (L (p.e i)),← p.expand (L (p.e j))]
  simp only [rows,gram,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    mul_comm]

theorem volume_rate {x : E} (hg : MetricAt g x) (v : E)
    (hp : 0 < (gram p (g x)).det) :
    HasDerivAt (fun t : ℝ => volumeDensity p g (x + t • v))
      (p.tr (gamma g x v) * volumeDensity p g x) 0 := by
  let l := fun t : ℝ => x + t • v
  have h₀ : l 0 = x := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  let A := fun t => gram p (g (l t))
  have he : A 0 = gram p (g x) := by simp [A,h₀]
  let R := rows p (gamma g x v)
  have h : MD A (R * A 0 + A 0 * Rᵀ) 0 := by
    intro i j
    rw [he,rows_action,← hg.rule]
    have hd : HasFDerivAt (fun z => g z (p.e i) (p.e j))
        (((fderiv ℝ g x).flip (p.e i)).flip (p.e j)) x := by
      have h₁ := (hg.smooth.differentiableAt (by norm_num)).hasFDerivAt
      simpa using (h₁.clm_apply (hasFDerivAt_const (p.e i) x)).clm_apply
        (hasFDerivAt_const (p.e j) x)
    have hd' : HasFDerivAt (fun z => g z (p.e i) (p.e j))
        (((fderiv ℝ g x).flip (p.e i)).flip (p.e j)) (l 0) := h₀.symm ▸ hd
    exact hd'.comp_hasDerivAt 0 hl
  have hdet : 0 < (A 0).det := he.symm ▸ hp
  have hr := det_variation R h hdet
  rw [he,rows_trace] at hr
  exact hr

end BoundaryArea.Neumann
end

/-! 由体积元的微分得到坐标散度公式。 -/
noncomputable section
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Frame (Fin m) E)
    {g : E → Form E} {X : E → E} {x : E}

theorem component_rate (hg : MetricAt g x) (hp : 0 < (gram p (g x)).det)
    (hX : DifferentiableAt ℝ X x) (a : E →L[ℝ] ℝ) (v : E) :
    HasDerivAt (fun t : ℝ => volumeDensity p g (x + t • v) * a (X (x + t • v)))
      (volumeDensity p g x * (p.tr (gamma g x v) * a (X x) + a (fderiv ℝ X x v))) 0 := by
  let l := fun t : ℝ => x + t • v
  have h₀ : l 0 = x := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt X (fderiv ℝ X x) (l 0) := by rw [h₀]; exact hX.hasFDerivAt
  have h := (volume_rate p hg v hp).fun_mul
    (a.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hl))
  refine h.congr_deriv ?_
  simp only [Function.comp_apply,l,zero_smul,add_zero]
  ring

theorem density_div (hg : MetricAt g x) (hp : 0 < (gram p (g x)).det)
    (hX : DifferentiableAt ℝ X x) :
    (∑ i, deriv (fun t : ℝ => volumeDensity p g (x+t • p.e i) * p.a i (X (x+t • p.e i))) 0) =
      volumeDensity p g x * divAt p (gamma g) X x := by
  simp_rw [fun i => (component_rate p hg hp hX (p.a i) (p.e i)).deriv]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,divAt,field,nabla,map_add]
  have h₀ : (gamma g x).flip (X x) = gamma g x (X x) := by
    ext u
    exact hg.symm u _
  rw [h₀,Frame.value p (fderiv ℝ X x),add_comm (∑ i, p.a i _)]
  have ht : (∑ i, p.tr (gamma g x (p.e i)) * p.a i (X x)) = p.tr (gamma g x (X x)) := by
    conv_rhs => rw [← p.expand (X x)]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [ht]

end BoundaryArea.Neumann
end

/-! 边界面积元与体积元的精确比例。用第一行替换，不需要展开七阶行列式。 -/
noncomputable section
set_option maxHeartbeats 1450000
open Matrix
namespace BoundaryArea.Neumann
open LC Radial
variable {m : ℕ}

theorem replace_top (A : Mat (m+1)) (q : Fin (m+1) → ℝ)
    (h : ∀ j, (∑ i, q i * A i j) = if j = 0 then 1 else 0) :
    (A.submatrix Fin.succ Fin.succ).det = q 0 * A.det := by
  let r := ∑ i, q i • A i
  let B := A.updateRow 0 r
  have hr (j : Fin (m+1)) : B 0 j = if j = 0 then 1 else 0 := by
    simpa only [B,r,Matrix.updateRow_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using h j
  have hb : B.submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [B]
  have hd : B.det = q 0 * A.det := Matrix.det_updateRow_sum A 0 q
  rw [← hd,Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · simp only [hr,if_pos,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,hb]
  · intro j _ hj
    rw [hr,if_neg hj,mul_zero,zero_mul]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Frame (Fin (m+1)) E) {G : Form E} {h : E →L[ℝ] ℝ}

theorem minor_gram (he : ∀ i, h (p.e i) = if i = 0 then 1 else 0)
    (ha : p.a 0 = h) (W : E) (hw : G W = h) :
    ((gram p G).submatrix Fin.succ Fin.succ).det = h W * (gram p G).det := by
  have hh (j) : (∑ i, p.a i W * gram p G i j) = if j = 0 then 1 else 0 := by
    rw [← he,← hw]
    conv_rhs => rw [← p.expand W]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,gram,Matrix.of_apply]
  have h₁ := replace_top (gram p G) (fun i => p.a i W) hh
  simpa only [ha] using h₁

theorem normal_density (he : ∀ i, h (p.e i) = if i = 0 then 1 else 0)
    (ha : p.a 0 = h) (W : E) (hw : G W = h) (hp : 0 < h W) (X : E) :
    Real.sqrt ((gram p G).submatrix Fin.succ Fin.succ).det *
      G (-(Real.sqrt (h W))⁻¹ • W) X = -(Real.sqrt (gram p G).det * h X) := by
  rw [minor_gram p he ha W hw,Real.sqrt_mul hp.le,map_smul,hw,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hn := (Real.sqrt_pos.mpr hp).ne'
  field_simp

end BoundaryArea.Neumann
end
