import BoundaryArea.Contact
import BoundaryArea.Interior

/-! 边界局部屏障。使用短的环境测地线，避免预设带约束的极小线在接触点已光滑。 -/
noncomputable section
open Set Filter Metric Topology Manifold Bundle
open scoped Manifold
namespace BoundaryArea.Intrinsic
open Rigidity

def Barrier (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ 0 ≤ f 0 ∧ 0 ≤ f 1 ∧
  ∀ t ∈ Ioo (0:ℝ) 1, f t ≤ 0 → deriv f t = 0 →
    (∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u) ∧ ∃ q < 0, HasDerivAt (deriv f) q t

theorem Barrier.positive {f : ℝ → ℝ} (h : Barrier f) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < f t := by
  by_contra! hn
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) h.1
  have hmin : ∃ s ∈ Ioo (0:ℝ) 1, f s ≤ 0 ∧ IsMinOn f (Icc 0 1) s := by
    rcases (show f u ≤ 0 from (hm (Ioo_subset_Icc_self ht)).trans hn).eq_or_lt with he|he
    · have ht' : f t = f u := le_antisymm (hn.trans_eq he.symm) (hm (Ioo_subset_Icc_self ht))
      exact ⟨t,ht,hn,fun z hz => ht'.trans_le (hm hz)⟩
    · refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he.le,hm⟩
      · intro e
        exact he.not_ge (e ▸ h.2.1)
      · intro e
        subst u
        exact he.not_ge h.2.2.1
  obtain ⟨s,hs,hs₀,hsmin⟩ := hmin
  have hl := hsmin.isLocalMin (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨hf,q,hq,hd⟩ := h.2.2.2 s hs hs₀ hl.deriv_eq_zero
  exact hq.not_ge (minimum_second hl hf hd)

theorem Barrier.nonneg {f : ℝ → ℝ} (h : Barrier f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ f t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he]
    exact h.2.1
  rcases ht.2.eq_or_lt with he'|he'
  · rw [he']
    exact h.2.2.1
  exact (h.positive ⟨he,he'⟩).le

variable {X : Type*} [MetricSpace X] {O : Set X}

/-- 允许在每个边界点选不同的环境正规邻域。
    δ 是环境距离在该邻域上的限制，f 是沿唯一环境短线的有符号高度。
    限制距离不超过内蕴距离，若连接线留在流形内则可反向比较。 -/
def ShortCharts (O : Set X) : Prop :=
  ∀ p ∉ O, ∃ U ∈ 𝓝 p, ∃ δ : X → X → ℝ,
    (∀ a ∈ U, ∀ b ∈ U, δ a b ≤ dist a b) ∧
    ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ f : ℝ → ℝ, Barrier f ∧
      ((∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) → dist a b ≤ δ a b) ∧
      (a ≠ p → b ≠ p → δ a p + δ p b ≤ δ a b → ∃ t ∈ Ioo (0:ℝ) 1, f t = 0)

theorem ShortCharts.strict (c : ShortCharts O) {p : X} (hp : p ∉ O) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a ≠ p → b ≠ p →
      dist a b < dist a p + dist p b := by
  obtain ⟨U,hu,δ,hd,hs⟩ := c p hp
  refine ⟨U,hu,?_⟩
  intro a ha b hb hab hap hbp
  obtain ⟨f,hf,hl,he⟩ := hs a ha b hb hab
  by_contra! hh
  have hpu := mem_of_mem_nhds hu
  obtain ⟨t,ht,hz⟩ := he hap hbp
    ((add_le_add (hd a ha p hpu) (hd p hpu b hb)).trans
    (hh.trans (hl (fun _ h => hf.nonneg h))))
  exact (hf.positive ht).ne' hz

end BoundaryArea.Intrinsic
