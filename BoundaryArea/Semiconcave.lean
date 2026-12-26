import BoundaryArea.Shape
import BoundaryArea.Weak

/-!
# 半凹上界及极点截断所需的控制量
H 是光滑距离近似的切向 Hessian，V 是相应的梯度。
这里的输入只需 H 的二次型上界，无需控制负特征值的绝对值。
-/
noncomputable section
open MeasureTheory Matrix Set Filter Topology
namespace BoundaryArea
open Radial
variable {m : ℕ} {K : ℝ} {H : Mat m}

/-- 半凹给出的上界。 -/
def Upper (H : Mat m) (K : ℝ) : Prop :=
  ∀ V, V ⬝ᵥ (H *ᵥ V) ≤ K * (V ⬝ᵥ V)

lemma Upper.trace (h : Upper H K) : H.trace ≤ m*K := by
  have hd (i : Fin m) : H i i ≤ K := by
    have ht := h (Pi.single i 1)
    rw [mulVec_single_one,single_dotProduct,single_dotProduct] at ht
    simpa using ht
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  simpa [Matrix.trace,Matrix.diag_apply] using hh

/-- α, β 已吸收截断因子，R 为一阶项。 -/
def LocalBound (m : ℕ) (K u : ℝ) : Prop :=
  ∃ (H : Mat m) (V : Fin m → ℝ) (α β R : ℝ), Upper H K ∧
    V ⬝ᵥ V ≤ 1 ∧ α ∈ Icc 0 K ∧ β ∈ Icc 0 K ∧ R ≤ K ∧
    u = α*H.trace + β*(V ⬝ᵥ (H *ᵥ V)) + R

def ceiling (m : ℕ) (K : ℝ) := K*(m*K)+K*K+K

theorem LocalBound.le {u : ℝ} (h : LocalBound m K u) : u ≤ ceiling m K := by
  obtain ⟨H,V,α,β,R,hH,hV,ha,hb,hR,rfl⟩ := h
  have hk := ha.1.trans ha.2
  have hv := (hH V).trans (mul_le_of_le_one_right hk hV)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hH.trace ha.1 |>.trans
      (mul_le_mul_of_nonneg_right ha.2 (by positivity)))
    (mul_le_mul_of_nonneg_left hv hb.1 |>.trans
      (mul_le_mul_of_nonneg_right hb.2 hk))) hR

theorem local_average {u v : ℝ} (hu : LocalBound m K u) (hv : LocalBound m K v) :
    (u+v)/2 ≤ ceiling m K := by linarith only [hu.le,hv.le]

/-- 环带上梯度及场的范数上界分别为 A/δ 和 B δ²/δᵐ。 -/
theorem annulus_product {A B δ x y z : ℝ} (m : ℕ) (hp : 0 < δ)
    (hx : x ≤ A / δ) (hy : y ≤ B * δ^2 / δ^m)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hz : |z| ≤ x*y) :
    |z| ≤ A*B*δ / δ^m := by
  refine hz.trans ((mul_le_mul hx hy hy' (hx'.trans hx)).trans_eq ?_)
  field_simp

end BoundaryArea
