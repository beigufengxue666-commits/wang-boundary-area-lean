import BoundaryArea.SliceFatou

/-! 点态余项、截面余弦比较以及短弦的统一估计。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

/-- L 为弧长，b 为终点外法向余弦，D 为真实出口微分的体积因子。 -/
def gain (D L b : ℝ) := D * (2 + 1 / b^2 - 3 / (b*L))

theorem gain_gap {D L b : ℝ} (hd : 0 ≤ D) (hL : 0 < L) (hb : 0 < b)
    (h : D * b ≤ L^3) :
    2 * D - 4 ≤ gain D L b ∧
    (gain D L b = 2 * D - 4 → L = 2*b ∧ D * b = L^3) := by
  have E : (gain D L b - (2*D-4)) * (b^3*L) =
      4*b^3*L + D*b*(L-3*b) := by
    unfold gain
    field_simp
    ring
  have H : 0 < b^3*L := by positivity
  by_cases h₀ : 3*b ≤ L
  · have hp := mul_nonneg (mul_nonneg hd hb.le) (sub_nonneg.mpr h₀)
    have h₁ : 0 < 4*b^3*L := by positivity
    have h₂ : 0 < gain D L b - (2*D-4) :=
      pos_of_mul_pos_left (by rw [E]; exact add_pos_of_pos_of_nonneg h₁ hp) H.le
    exact ⟨(sub_pos.mp h₂).le,fun he => False.elim ((sub_pos.mp h₂).ne' he)⟩
  have h₁ := sub_pos.mpr (lt_of_not_ge h₀)
  have h₂ : 0 < L*(L+b) := by positivity
  have E' : (gain D L b - (2*D-4)) * (b^3*L) =
      (L^3-D*b)*(3*b-L) + (L-2*b)^2*(L*(L+b)) := by rw [E];ring
  have h₃ := mul_nonneg (sub_nonneg.mpr h) h₁.le
  have h₄ := mul_nonneg (sq_nonneg (L-2*b)) h₂.le
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [E']; exact add_nonneg h₃ h₄) H),?_⟩
  intro he
  rw [he,sub_self,zero_mul] at E'
  have hs : (L-2*b)^2 = 0 :=
    (mul_eq_zero.mp (show (L-2*b)^2*(L*(L+b)) = 0 by linarith only [h₃,h₄,E'])).resolve_right h₂.ne'
  have hu : L^3-D*b = 0 :=
    (mul_eq_zero.mp (show (L^3-D*b)*(3*b-L) = 0 by linarith only [h₃,h₄,E'])).resolve_right h₁.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hs),(sub_eq_zero.mp hu).symm⟩

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

/-- 在深度 r 的截面上，沿弦后退 t，新的入射余弦为 a。
k 是严格小于 1 的形算子下界。 -/
structure Hit (D L b r k K J t a : ℝ) : Prop where
  step : t ∈ Ioo 0 L
  pos : 0 < a
  near : b*t ≤ 2*r
  depth : r ≤ b*t
  quadratic : b*t ≤ r + K*t^2
  angle : a ≤ b - k*(1-b^2)*t
  area : D * (1-t/L)^3 * (b/a) * (1+k*r)^3 ≤ J

variable {D L b r k K J t a : ℝ}

theorem cube_lower {x : ℝ} (hx : -1 ≤ x) : 1 + 3*x ≤ (1+x)^3 := by
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ x+3 by linarith)
  linarith only [h]

theorem Hit.factors (h : Hit D L b r k K J t a)
    (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    1 + k*(1-b^2)*r/b^2 ≤ b/a ∧ 1 + 3*k*r ≤ (1+k*r)^3 := by
  have hp := h.pos
  have hc : 0 ≤ k*(1-b^2) := mul_nonneg hk (by nlinarith)
  have ht := h.step.1
  have ha : a ≤ b := h.angle.trans (sub_le_self _ (mul_nonneg hc ht.le))
  constructor
  · calc
      _ ≤ 1 + k*(1-b^2)*(b*t)/b^2 := by
        gcongr
        exact h.depth
      _ = 1 + k*(1-b^2)*t/b := by field_simp
      _ ≤ 1 + k*(1-b^2)*t/a := by gcongr
      _ ≤ b/a := by
        rw [← le_sub_iff_add_le',div_sub_one hp.ne']
        exact div_le_div_of_nonneg_right (by linarith only [h.angle]) hp.le
  · rw [mul_assoc]
    exact cube_lower (by linarith [mul_nonneg hk hr.le])

theorem Hit.linear (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    D * (1 - 3*t/L) * (1 + k*(2 + 1/b^2)*r) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 3*t/L ≤ (1-t/L)^3 := by
    have hh := cube_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have hm : 1+k*(2+1/b^2)*r ≤ b/a * (1+k*r)^3 := by
    calc
      _ = 1 + k*(1-b^2)*r/b^2 + 3*k*r := by field_simp;ring
      _ ≤ (1+k*(1-b^2)*r/b^2)*(1+3*k*r) := by
        linarith only [mul_nonneg h₃ (show 0 ≤ 3*k*r by positivity)]
      _ ≤ _ := by have ha := h.pos;gcongr
  apply le_trans _ h.area
  rw [mul_assoc (D * (1-t/L)^3)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl hd) hm (by positivity) (by positivity)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {D L b r k K J t a : ℝ}

theorem Hit.step_bound (h : Hit D L b r k K J t a)
    (hb : 0 < b) (hr : 0 < r) (hK : 0 ≤ K) :
    t/r ≤ (1 + 4*K*r/b^2)/b := by
  have h₁ : t ≤ 2*r/b := (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact h.near)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.step.1.le h₁ 2) hK
  rw [div_le_iff₀ hr]
  calc
    _ ≤ (r + K*(2*r/b)^2)/b := (le_div_iff₀ hb).mpr (by linarith only [h.quadratic,h₂])
    _ = _ := by field_simp;ring

def minor (D L b r k K : ℝ) :=
  D * (k*(2+1/b^2) - 3*((1+4*K*r/b^2)/b)/L * (1+k*(2+1/b^2)*r))

theorem Hit.minor_le (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) (hK : 0 ≤ K) :
    minor D L b r k K ≤ (J-D)/r := by
  have hL := h.step.1.trans h.step.2
  have ht := h.step_bound hb hr hK
  calc
    _ ≤ D * (k*(2+1/b^2) - 3*(t/r)/L * (1+k*(2+1/b^2)*r)) := by unfold minor;gcongr
    _ = (D * (1-3*t/L) * (1+k*(2+1/b^2)*r)-D)/r := by field_simp;ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right (h.linear hd hb hu hr hk) D) hr.le

theorem minor_limit {r k : ℕ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hr : Tendsto r atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1)) :
    Tendsto (fun n => minor D L b (r n) (k n) K) atTop (𝓝 (gain D L b)) := by
  have h : Continuous (fun y : ℝ × ℝ => minor D L b y.1 y.2 K) := by
    unfold minor
    fun_prop
  have he : minor D L b 0 1 K = gain D L b := by
    unfold minor gain
    field_simp
    ring
  rw [← he]
  exact h.continuousAt.tendsto.comp (hr.prodMk_nhds hk)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {D L b r k K J t a : ℝ}

theorem Hit.coarse (h : Hit D L b r k K J t a) (hd : 0 ≤ D)
    (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    D * (1 - 3*t/L) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 3*t/L ≤ (1-t/L)^3 := by
    have hh := cube_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have h₄ : 1 ≤ b/a := by linarith
  have h₅ : 1 ≤ (1+k*r)^3 := by linarith [show 0 ≤ 3*k*r by positivity]
  have hp := h.pos
  exact (mul_le_mul_of_nonneg_left hl hd).trans
    ((le_mul_of_one_le_right (by positivity) h₄).trans
      ((le_mul_of_one_le_right (by positivity) h₅).trans h.area))

/-- 同一常数覆盖截面可达与不可达两种方向。对于不可达的很短的弦，只用 D ≤ K L²。 -/
theorem uniform_loss (hd : 0 ≤ D) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1)
    (hD : D*b ≤ L^3) (hs : L ≤ K*b)
    (hr : 0 < r) (hk : 0 ≤ k) (hJ : 0 ≤ J)
    (H : K*r < L^2 → ∃ t a, Hit D L b r k K J t a) :
    -(6*K^2+4) ≤ (J-D)/r := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₂ : D ≤ K*L^2 := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ ≤ L^3 := hD
      _ = L*L^2 := by ring
      _ ≤ K*b*L^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by ring
  apply (le_div_iff₀ hr).mpr
  by_cases h : K*r < L^2
  · obtain ⟨t,a,h'⟩ := H h
    have ht := h'.step.1
    have h₃ : D*(3*t/L) ≤ 6*K^2*r := by
      calc
        _ ≤ K*L^2*(3*t/L) := by gcongr
        _ = 3*K*L*t := by field_simp
        _ ≤ 3*K*(K*b)*t := by gcongr
        _ = 3*K^2*(b*t) := by ring
        _ ≤ 3*K^2*(2*r) := mul_le_mul_of_nonneg_left h'.near (by positivity)
        _ = _ := by ring
    linarith only [h'.coarse hd hb hu hr hk,h₃,hr]
  · have h₃ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hK.le
    linarith only [h₂,h₃,hr,hJ,mul_nonneg (sq_nonneg K) hr.le]

end BoundaryArea.Collar
end
