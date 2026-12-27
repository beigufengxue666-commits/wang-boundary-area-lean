import BoundaryArea.ExpRays
import BoundaryArea.Barrier

/-! 切向加速度严格为负时，从边界出发、在半空间内结束的短径向线必严格向内。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

open Intrinsic

theorem start_positive {H V A : ℝ → ℝ}
    (h₀ : H 0 = 0) (h₁ : 0 ≤ H 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (V t) t)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (A t) t)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, V t = 0 → A t < 0) :
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ H t) ∧ 0 < V 0 := by
  have hb : Barrier H := by
    refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt,h₀.ge,h₁,?_⟩
    intro t ht _ h
    have he : deriv H =ᶠ[𝓝 t] V := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact (hd s hs).deriv
    have hu := Ioo_subset_Icc_self ht
    rw [he.eq_of_nhds] at h
    refine ⟨?_,_,hn t hu h,(ha t hu).congr_of_eventuallyEq he⟩
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hd s hs).differentiableAt
  refine ⟨fun t ht => hb.nonneg ht,?_⟩
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s ∈ Ioo 0 t, 0 < V s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht'
    have h : t ∈ Ioo (0:ℝ) 1 := ⟨ht,ht'⟩
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope H V h.1
      (fun u hu => (hd u (Icc_subset_Icc_right h.2.le hu)).continuousAt.continuousWithinAt)
      (fun u hu => hd u ⟨hu.1.le,hu.2.le.trans h.2.le⟩)
    refine ⟨s,hs,?_⟩
    rw [he,h₀,sub_zero,sub_zero]
    exact div_pos (hb.positive h) h.1
  by_contra! hbad
  have hz := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), V t < 0 := by
    rcases hbad.eq_or_lt with e|e
    · have ht := (ha 0 hz).tendsto_slope_zero_right.eventually (eventually_lt_nhds (hn 0 hz e))
      filter_upwards [ht,self_mem_nhdsWithin] with t ht' ht₀
      have h₀ : 0 < t := ht₀
      simp only [zero_add,e,sub_zero,smul_eq_mul] at ht'
      by_contra! hh'
      exact ht'.not_ge (mul_nonneg (inv_nonneg.mpr h₀.le) hh')
    exact ((ha 0 hz).continuousAt.eventually (eventually_lt_nhds e)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  obtain ⟨t,ht,hv⟩ := ((Ioo_mem_nhdsGT hr : Ioo (0:ℝ) r ∈ 𝓝[>] 0) |>
    eventually_mem_set.mpr |>.and hh).exists
  obtain ⟨s,hs,h⟩ := hv
  exact h.not_ge (le_of_lt (hr' ⟨hs.1,hs.2.trans ht.2⟩))

end BoundaryArea.LC
