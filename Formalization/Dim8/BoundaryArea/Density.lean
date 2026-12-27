import BoundaryArea.Jacobi

/-!
# 由 Ricci 非负得到密度和迹的比较，并证明沿射线的取等刚性

A(s) 是除过 s 的 Jacobi 矩阵。令 R = A'A⁻¹，使用 (s² tr R)' 的平方恒等式。
-/

noncomputable section
open Matrix Set Filter Topology
namespace BoundaryArea.Radial.Frame
variable {m : ℕ} {L s : ℝ} (F : Frame m L)

/-- 径向 Ricci 非负，仅要求曲率矩阵的迹非负。 -/
def RicNonneg : Prop := ∀ r ∈ Ioo 0 L, 0 ≤ (F.K r).trace

def Q (r : ℝ) : ℝ := r^2 * (F.R r).trace
def density (r : ℝ) : ℝ := (F.A r).det
def jac (r : ℝ) : Mat m := r • F.A r
def shape (r : ℝ) : Mat m := (1/r) • (1 : Mat m) + F.R r

theorem shape_action (hs : s ∈ Ioc 0 L) :
    F.shape s * F.jac s = F.A s + s • F.B s := by
  have h := hs.1.ne'
  unfold shape jac
  rw [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul,
    Matrix.mul_smul, F.r_mul (Ioc_subset_Icc_self hs)]
  simp [h]

theorem q_cont (hs : s ∈ Icc 0 L) : ContinuousAt F.Q s := by
  obtain ⟨_, h⟩ := F.r_diff hs
  exact (continuousAt_id.pow 2).mul h.trace.continuousAt

theorem q_deriv (hs : s ∈ Ioc 0 L) :
    HasDerivAt F.Q (-(s^2)*((F.K s).trace + (F.R s * F.R s).trace)) s := by
  have h := ((hasDerivAt_id' s).fun_pow 2).fun_mul (F.riccati hs).trace
  refine h.congr_deriv ?_
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hn := hs.1.ne'
  norm_num
  field_simp
  ring

theorem q_anti (hric : F.RicNonneg) : AntitoneOn F.Q (Icc 0 L) := by
  apply anti_segment (fun _ h => F.q_cont h)
  intro r hr
  have hp := trace_square_nonneg _ (F.symmetric (Ioo_subset_Ioc_self hr))
  exact ⟨_, F.q_deriv (Ioo_subset_Ioc_self hr), mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (add_nonneg (hric r hr) hp)⟩

theorem trace_correction (hric : F.RicNonneg) (hs : s ∈ Ioc 0 L) :
    (F.R s).trace ≤ 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hs.1.le.trans hs.2⟩
  have h := F.q_anti hric h0 (Ioc_subset_Icc_self hs) hs.1.le
  have hn : F.Q 0 = 0 := by simp [Q]
  rw [hn] at h
  exact nonpos_of_mul_nonpos_right h (pow_pos hs.1 2)

/-- m=n-1。径向距离的 Laplacian 对应形算子之迹。 -/
theorem laplace_comparison (hric : F.RicNonneg) (hs : s ∈ Ioc 0 L) :
    (F.shape s).trace ≤ (m : ℝ)/s := by
  unfold shape
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  linarith only [F.trace_correction hric hs, show 1/s*(m : ℝ) = (m : ℝ)/s by ring]

theorem density_deriv (hs : s ∈ Icc 0 L) :
    HasDerivAt F.density ((F.R s).trace * F.density s) s :=
  (F.first s hs).det_trace _ (F.r_mul hs).symm

@[simp] theorem density_zero : F.density 0 = 1 := by simp [density, F.init]

theorem density_pos (hs : s ∈ Icc 0 L) : 0 < F.density s := by
  by_contra! h
  have hc : ContinuousOn F.density (Icc 0 s) :=
    fun _ hr => (F.density_deriv ⟨hr.1, hr.2.trans hs.2⟩).continuousAt.continuousWithinAt
  have hz : (0 : ℝ) ∈ Icc (F.density s) (F.density 0) := ⟨h, by simp⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hs.1 hc hz
  exact F.regular r ⟨hr.1, hr.2.trans hs.2⟩ he

theorem density_anti (hric : F.RicNonneg) : AntitoneOn F.density (Icc 0 L) := by
  apply anti_segment (fun _ h => (F.density_deriv h).continuousAt)
  intro r hr
  have hx : r ∈ Icc 0 L := ⟨hr.1.le, hr.2.le⟩
  exact ⟨_, F.density_deriv hx, mul_nonpos_of_nonpos_of_nonneg
    (F.trace_correction hric (Ioo_subset_Ioc_self hr)) (F.density_pos hx).le⟩

theorem density_le (hric : F.RicNonneg) (hs : s ∈ Icc 0 L) : F.density s ≤ 1 := by
  rw [← F.density_zero]
  exact F.density_anti hric ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1

theorem jac_det (s : ℝ) : (F.jac s).det = s^m * F.density s := by
  simp only [jac, Matrix.det_smul, Fintype.card_fin, density]

theorem jac_comparison (hric : F.RicNonneg) (hs : s ∈ Icc 0 L) :
    (F.jac s).det ≤ s^m := by
  rw [F.jac_det]
  exact mul_le_of_le_one_right (pow_nonneg hs.1 m) (F.density_le hric hs)

theorem density_rigid (hric : F.RicNonneg) (heq : F.density L = 1) (hs : s ∈ Icc 0 L) :
    F.density s = 1 := by
  exact le_antisymm (F.density_le hric hs)
    (heq ▸ F.density_anti hric hs (show L ∈ Icc 0 L from ⟨hs.1.trans hs.2, le_rfl⟩) hs.2)

private lemma vanish_trace (hric : F.RicNonneg) (heq : F.density L = 1) (hs : s ∈ Ioo 0 L) :
    (F.R s).trace = 0 := by
  have he : F.density =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact F.density_rigid hric heq ⟨hr.1.le, hr.2.le⟩
  have h := (F.density_deriv (s := s) ⟨hs.1.le, hs.2.le⟩).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq he)
  rw [F.density_rigid hric heq ⟨hs.1.le, hs.2.le⟩, mul_one] at h
  exact h

/-- 一个终点的密度取等，已足以迫使整条开射线上 R = 0。 -/
theorem R_zero (hric : F.RicNonneg) (heq : F.density L = 1) (hs : s ∈ Ioo 0 L) :
    F.R s = 0 := by
  have he : F.Q =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact show r^2 * (F.R r).trace = 0 by rw [F.vanish_trace hric heq hr, mul_zero]
  have h := (F.q_deriv (Ioo_subset_Ioc_self hs)).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he)
  have hz := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (pow_pos hs.1 2).ne')
  have hsym := F.symmetric (Ioo_subset_Ioc_self hs)
  exact trace_square_zero _ hsym
    (le_antisymm (by linarith only [hric s hs, hz]) (trace_square_nonneg _ hsym))

theorem matrix_rigid (hric : F.RicNonneg) (heq : F.density L = 1) (hs : s ∈ Icc 0 L) :
    F.A s = 1 := by
  ext i j
  have h := const_segment (L := L) (f := fun r => F.A r i j)
    (fun r hr => (F.first r hr i j).continuousAt) (by
      intro r hr
      have hr' : r ∈ Icc 0 L := ⟨hr.1.le, hr.2.le⟩
      have hB : F.B r = 0 := by rw [← F.r_mul hr', F.R_zero hric heq hr, zero_mul]
      have hd := F.first r hr' i j
      rw [hB] at hd
      exact hd) hs
  simpa only [F.init] using h

/-- 正文取等结论，平行标架中 Jξ(s) = s ξ，端点也包含在内。 -/
theorem jac_rigid (hric : F.RicNonneg) (hL : 0 < L) (heq : (F.jac L).det = L^m)
    (hs : s ∈ Icc 0 L) : F.jac s = s • (1 : Mat m) := by
  have he : F.density L = 1 := by
    rw [F.jac_det] at heq
    exact mul_left_cancel₀ (pow_pos hL m).ne' (by rw [mul_one]; exact heq)
  rw [jac, F.matrix_rigid hric he hs]

end BoundaryArea.Radial.Frame
