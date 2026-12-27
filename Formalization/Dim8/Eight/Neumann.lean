import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Neumann 问题的近似解归约。只用齐次 Neumann 拉普拉斯像的正交补，不假设有光滑调和延拓。 -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace
namespace BoundaryArea.Neumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem close (K : Submodule ℝ H) (v : H)
    (ann : ∀ y ∈ Kᗮ, inner ℝ y v = 0) : v ∈ closure (K : Set H) := by
  change v ∈ K.topologicalClosure
  rw [← K.orthogonal_orthogonal_eq_closure]
  exact (Kᗮ.mem_orthogonal v).mpr ann

theorem bound (K : Submodule ℝ H) (v : H)
    (ann : ∀ y ∈ Kᗮ, inner ℝ y v = 0) {b : ℝ}
    (h : ∀ y ∈ K, b ≤ ‖v-y‖^2) : b ≤ 0 := by
  have he : closure (K : Set H) ⊆ {y | b ≤ ‖v-y‖^2} :=
    closure_minimal (fun _ hy => h _ hy) (isClosed_le continuous_const (by fun_prop))
  have hh : b ≤ ‖v-v‖^2 := he (close K v ann)
  simpa using hh

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
abbrev Sq (μ : Measure X) := Lp ℝ 2 μ

theorem pair (u v : Sq μ) : inner ℝ u v = ∫ x, u x*v x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]

theorem energy (f : X → ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,pair]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,pow_two]

theorem scalar_bound [IsFiniteMeasure μ] (K : Submodule ℝ (Sq μ))
    (ann : ∀ y : Sq μ, (∀ z ∈ K, (∫ x, y x*z x ∂μ) = 0) → ∃ c : ℝ, ∀ᵐ x ∂μ, y x = c)
    (v : Sq μ) (hv : (∫ x, v x ∂μ) = 0)
    {b : ℝ} (h : ∀ z ∈ K, b ≤ ∫ x, (v x - z x)^2 ∂μ) : b ≤ 0 := by
  apply bound K v
  · intro y hy
    obtain ⟨c,hc⟩ := ann y (fun z hz => by
      rw [← pair]
      exact (K.mem_orthogonal' _).mp hy z hz)
    rw [pair]
    calc
      _ = ∫ x, c*v x ∂μ := integral_congr_ae (hc.mono fun x hx => by rw [hx])
      _ = 0 := by rw [integral_const_mul,hv,mul_zero]
  intro z hz
  rw [← real_inner_self_eq_norm_sq,pair]
  refine (h z hz).trans_eq (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub v z] with x hx
  rw [hx,Pi.sub_apply,pow_two]

/-- 将 Reilly 的边界项配方。这里只用第二基本形式在 V 上的二次下界。 -/
theorem complete_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V G : E) {H C l : ℝ} (hH : 7 ≤ H) (hc : ‖V‖^2 ≤ C) :
    7*l^2 - ‖G‖^2 ≤ H*l^2 + C - 2*inner ℝ V G := by
  have he := sq_nonneg ‖V-G‖
  rw [norm_sub_sq_real] at he
  linarith only [he,hc,mul_le_mul_of_nonneg_right hH (sq_nonneg l)]

end BoundaryArea.Neumann
end
