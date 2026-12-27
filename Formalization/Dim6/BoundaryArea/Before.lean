import BoundaryArea.Barrier

/-! 从边界处严格三角不等式得到内部最短线与径向真子段的内部性。 -/
noncomputable section
open Set Filter Metric Topology Manifold Bundle
open scoped Manifold
namespace BoundaryArea.Intrinsic
open Rigidity

variable {X : Type*} [MetricSpace X] {O : Set X}

theorem ShortCharts.before (h : ShortCharts O) {γ : ℝ → X} {L : ℝ} (hl : 0 < L)
    (hc : ContinuousOn γ (Icc 0 1))
    (hd : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist (γ a) (γ b) = |a-b| * L)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : γ t ∈ O := by
  by_contra hp
  obtain ⟨U,hu,hs⟩ := h.strict hp
  have hn := Icc_mem_nhds ht.1 ht.2
  have hv := (hc.continuousAt hn).preimage_mem_nhds hu
  have hh := inter_mem hn hv
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_set.mpr hh).filter_mono
    (nhdsWithin_le_nhds (s := Iio t)) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_set.mpr hh).filter_mono
    (nhdsWithin_le_nhds (s := Ioi t)) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change a < t at ha'
  change t < b at hb'
  have h₁ := hd a ha.1 t (Ioo_subset_Icc_self ht)
  have h₂ := hd t (Ioo_subset_Icc_self ht) b hb.1
  have h₃ := hd a ha.1 b hb.1
  rw [abs_of_neg (sub_neg.mpr ha')] at h₁
  rw [abs_of_neg (sub_neg.mpr hb')] at h₂
  rw [abs_of_neg (sub_neg.mpr (ha'.trans hb'))] at h₃
  have ha₀ : γ a ≠ γ t := dist_pos.mp (h₁.symm ▸ mul_pos (neg_pos.mpr (sub_neg.mpr ha')) hl)
  have hb₀ : γ t ≠ γ b := dist_pos.mp (h₂.symm ▸ mul_pos (neg_pos.mpr (sub_neg.mpr hb')) hl)
  have hab : γ a ≠ γ b := dist_pos.mp
    (h₃.symm ▸ mul_pos (neg_pos.mpr (sub_neg.mpr (ha'.trans hb'))) hl)
  have e := hs (γ a) ha.2 (γ b) hb.2 hab ha₀ hb₀.symm
  linarith only [e,h₁,h₂,h₃]

theorem ShortCharts.segments (h : ShortCharts O) (hs : Segments (univ : Set X)) :
    Segments O := by
  intro x hx y hy
  obtain ⟨γ,h₀,h₁,hc,_,hd⟩ := hs x (mem_univ _) y (mem_univ _)
  refine ⟨γ,h₀,h₁,hc,?_,hd⟩
  intro t ht
  by_cases e : x = y
  · have he := hd 0 (left_mem_Icc.mpr zero_le_one) t ht
    rw [h₀,← e,dist_self,mul_zero] at he
    rwa [← dist_eq_zero.mp he]
  rcases ht.1.eq_or_lt with h₀'|h₀'
  · rwa [← h₀',h₀]
  rcases ht.2.eq_or_lt with h₁'|h₁'
  · rwa [h₁',h₁]
  exact h.before (dist_pos.mpr e) hc hd ⟨h₀',h₁'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem inside_segments [CompactSpace M] (h : ShortCharts (I.interior M)) :
    Segments (I.interior M) := h.segments (minimizing I)

end BoundaryArea.Intrinsic
