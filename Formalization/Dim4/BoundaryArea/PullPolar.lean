import BoundaryArea.PolarEnd
import BoundaryArea.Variation

/-! 拉回度量的径向与角向公式。正时间使用真实端点微分，原点取初始内积。 -/
noncomputable section
open Classical
set_option maxHeartbeats 1600000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {θ : U} {u : Fin m → U} {v : E} {e : Fin m → E}

variable {x : E} {Φ : (E × E) × ℝ → E × E} {L : U →L[ℝ] E} {s : ℝ}
    {g : E → Form E} {F : Fin m → ℝ → E}

def polarMetric (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (x : E)
    (L : U →L[ℝ] E) (y a b : U) : ℝ :=
  if y = 0 then inner ℝ a b else
    let D := fderiv ℝ (polarEnd Φ x L) y
    g (polarEnd Φ x L y) (D a) (D b)

theorem cancel_radius {P : U →L[ℝ] E} {J A : Mat m} (hs : 0 < s)
    (ha : J = s • A) (h : ∀ j, s • P (u j) = assemble e (fun i => J i j)) :
    ∀ j, P (u j) = assemble e (fun i => A i j) := by
  intro j
  apply (smul_right_injective E hs.ne')
  dsimp only
  rw [h,ha]
  simp only [assemble,Matrix.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

namespace Launched
variable (d : Launched g Φ x v e F) [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
include d

theorem polar_metric (hd : Module.finrank ℝ E = m+1) (hu : Module.finrank ℝ U = m+1)
    (ho : Orthonormal ℝ (Fin.cons θ u : Fin (m+1) → U))
    (hL : L θ = v) (he : ∀ j, L (u j) = e j) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      ContDiffAt ℝ 3 (polarEnd Φ x L) (s • θ) ∧
      ∀ A : Mat m, variationJ g Φ x v e F s = s • A → ∀ a b : U,
        polarMetric g Φ x L (s • θ) a b = inner ℝ a b +
          ((A *ᵥ projected u a) ⬝ᵥ (A *ᵥ projected u b) - projected u a ⬝ᵥ projected u b) := by
  have hθ : ‖θ‖ = 1 := by simpa only [Fin.cons_zero] using ho.1 0
  have h₁ : Ortho (innerSL ℝ) (Fin.cons θ u) := orthonormal_iff_ite.mp ho
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hP : Tendsto (fun t : ℝ => ((x,v),t)) (𝓝 0) (𝓝 ((x,v),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc := eventually_all.mpr fun j => ht.eventually ((d.angular j).smooth.eventually (by simp))
  filter_upwards [hP.eventually d.regular,hc,d.frame,eventually_all.mpr (d.expand hd)]
    with t hp hc' hf hx
  intro ht'
  refine ⟨polar_diff ht' hθ hL hp.1,?_⟩
  intro A hA a b
  have hne : t • θ ≠ 0 := smul_ne_zero ht'.ne' (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
  simp only [polarMetric,if_neg hne,polar_end ht' hθ hL]
  apply polar_pair hu h₁ hf (polar_radial ht' hθ hL hp.1 hp.2) _ a b
  apply cancel_radius ht' hA
  intro j
  have hj : ‖u j‖ = 1 := by simpa only [Fin.cons_succ] using ho.1 j.succ
  have ho' : inner ℝ θ (u j) = 0 := (ortho_launch h₁ j).2.2
  exact (polar_angular ht' hθ hj ho' hL (he j) hp.1
    ((hc' j).differentiableAt (by norm_num))).trans (hx j)

end Launched
end BoundaryArea.LC
