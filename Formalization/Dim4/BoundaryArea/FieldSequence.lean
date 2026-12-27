import BoundaryArea.TraceBound
import BoundaryArea.SmallRadii

/-! 单一极点、单一截断半径上的局部数据。H 是协变 Hessian，V 是梯度，
W 是未光滑化的距离梯度。只对离开极点邻域的点要求逼近。 -/
noncomputable section
open Set Metric Filter Topology MeasureTheory Matrix
namespace BoundaryArea.Weak
open Radial
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {p : S} {L δ : ℝ} {d : S → ℝ}

def truncated (p : S) (δ : ℝ) (J : S → Jet) (x : S) :=
  cut δ (dist x p) * (J x).div

def flux (p : S) (δ : ℝ) (W : S → Coeff 3) (J : S → Jet) (x : S) :=
  cutD δ (dist x p) * (W x ⬝ᵥ (J x).V) / (2*(J x).b)

structure Family (p : S) (L δ : ℝ) (d : S → ℝ) where
  J : ℕ → S → Jet
  W : S → Coeff 3
  K : ℝ
  hK : 0 ≤ K
  hW : ∀ x, W x ⬝ᵥ W x ≤ 1
  slope : ∀ j, ∀ x, δ/2 ≤ dist x p → dist x p ≤ L * (J j x).b
  upper : ∀ j, ∀ x, δ/2 ≤ dist x p → Upper (J j x).H K
  cont : ∀ j, Continuous (flux p δ W (J j))
  coords : ∀ j, LocalDivergence (fun x => truncated p δ (J j) x + flux p δ W (J j) x)
  limit : ∀ᵐ x ∂area S, δ/2 ≤ dist x p → Tendsto (fun j => (J j x).div) atTop (𝓝 (d x))

namespace Family
variable (f : Family p L δ d)

theorem lower (hl : 0 < L) (j : ℕ) {x : S} (hx : δ/2 ≤ dist x p) :
    δ/(2*L) ≤ (f.J j x).b := by
  apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
  linarith only [hx,f.slope j x hx]

theorem majorant (hl : 0 < L) (hδ : 0 < δ) (j : ℕ) (x : S) :
    truncated p δ (f.J j) x ≤ Jet.major f.K (δ/(2*L)) := by
  have hK := f.hK
  have hn : 0 ≤ Jet.major f.K (δ/(2*L)) := by unfold Jet.major; positivity
  unfold truncated
  rcases lt_or_ge (dist x p) (δ/2) with hx|hx
  · rw [(cut_zero hδ hx).1,zero_mul]
    exact hn
  have hd := (f.J j x).bound hK (by positivity) (f.lower hl j hx) (f.upper j x hx)
  exact (mul_le_mul_of_nonneg_left hd (cut_unit _ _).1).trans
    (mul_le_of_le_one_left hn (cut_unit _ _).2)

theorem flux_estimate {A : ℝ} (ha : 0 ≤ A) (hA : ∀ b > 0, ∀ r, |cutD b r| ≤ A/b)
    (hl : 0 < L) (hδ : 0 < δ) (j : ℕ) (x : S) :
    |flux p δ f.W (f.J j) x| ≤
      (ball p (2*δ)).indicator (fun _ => A*L*δ/δ^3) x := by
  unfold flux
  by_cases he : x ∈ ball p (2*δ)
  · rw [indicator_of_mem he]
    rcases lt_or_ge (dist x p) (δ/2) with hx|hx
    · rw [(cut_zero hδ hx).2,zero_mul,zero_div,abs_zero]
      positivity
    exact (f.J j x).flux_bound hδ (lt_of_lt_of_le (by positivity) (f.lower hl j hx))
      ha hx (f.slope j x hx) (f.hW x) (hA _ hδ _)
  · have hh := le_of_not_gt (mt mem_ball.mpr he)
    rw [indicator_of_notMem he,(cut_one hδ hh).2,zero_mul,zero_div,abs_zero]

theorem convergence (hδ : 0 < δ) : ∀ᵐ x ∂area S, Tendsto (fun j => truncated p δ (f.J j) x)
    atTop (𝓝 (cut δ (dist x p) * d x)) := by
  filter_upwards [f.limit] with x hx
  rcases lt_or_ge (dist x p) (δ/2) with h|h
  · simp only [truncated,(cut_zero hδ h).1,zero_mul]
    exact tendsto_const_nhds
  exact (hx h).const_mul _

end Family
end BoundaryArea.Weak
