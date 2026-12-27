import Eight.VerifyShortA
import Eight.VerifyShortB
import Eight.VerifyLongA
import Eight.VerifyLongB

noncomputable section
namespace BoundaryArea.Eighth
open Set
theorem on_triangle {P : ℝ → ℝ → ℝ}
    (h : ∀ {u v : ℝ}, u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 → 0 ≤ P u (u*v))
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hzt : z ≤ t) : 0 ≤ P t z := by
  rcases ht.1.eq_or_lt with he|hp
  · simpa [show z = 0 by linarith [hz.1]] using h ht (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  have hq := h ht (show z/t ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hz.1 hp.le,(div_le_one hp).mpr hzt⟩)
  rwa [mul_div_cancel₀ _ hp.ne'] at hq

theorem sRes_nonneg {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ sRes t z := by
  rcases le_total z t with h|h
  · exact on_triangle (P:=sRes) boundShortA ht hz h
  exact on_triangle (P:=fun y x => sRes x y) boundShortB hz ht h

theorem lRes_nonneg {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ lRes t z := by
  have h₁ : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h₂ : 1-z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  rcases le_total (1-z) (1-t) with h|h
  · simpa using on_triangle (P:=fun x y => lRes (1-x) (1-y)) boundLongA h₁ h₂ h
  simpa using on_triangle (P:=fun y x => lRes (1-x) (1-y)) boundLongB h₂ h₁ h

end BoundaryArea.Eighth
end
