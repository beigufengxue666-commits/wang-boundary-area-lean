import BoundaryArea.GeoDependence

/-! 严格向内的初速度给出同一个时间窗口，其中每组邻近的向内数据都进入内部。 -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E]

theorem along_short {P : E × ℝ → Prop} {q : E}
    (hp : ∀ᶠ z in 𝓝 (q,(0:ℝ)), P z) :
    ∀ᶠ z in 𝓝 (q,(0:ℝ)), ∀ s ∈ Icc 0 z.2, P (z.1,s) := by
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp hp
  filter_upwards [ball_mem_nhds (q,(0:ℝ)) hr] with z hz
  intro s hs
  apply h
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz ⊢
  refine ⟨hz.1,?_⟩
  change dist s 0 < r
  have ht : dist z.2 0 < r := hz.2
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact lt_of_le_of_lt hs.2 (by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hs.1.trans hs.2)] using ht)

variable [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}
    {h : E →L[ℝ] ℝ}

theorem inward_uniform (hv : 0 < h v) (hc : ContinuousAt Φ ((x,v),0))
    (hr : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), Runs g Φ z) :
    ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), 0 ≤ h z.1.1 → 0 < z.2 → 0 < h (Φ z).1 := by
  have hp : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), 0 < h (Φ z).2 :=
    (h.continuous.continuousAt.comp hc.snd).eventually (eventually_gt_nhds
      (by change 0 < h (Φ ((x,v),0)).2; rw [hr.self_of_nhds.1]; exact hv))
  filter_upwards [hr,along_short (hr.and hp)] with z hz hi
  intro h₀ ht
  let H := fun s : ℝ => h (Φ (z.1,s)).1
  let D := fun s : ℝ => h (Φ (z.1,s)).2
  have hd (s) (hs : s ∈ Icc 0 z.2) : HasDerivAt H (D s) s :=
    h.hasFDerivAt.comp_hasDerivAt _ (hi s hs).1.2.1
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope H D ht
    (fun t ht' => (hd t ht').continuousAt.continuousWithinAt)
    (fun t ht' => hd t (Ioo_subset_Icc_self ht'))
  have hg : 0 < D s := (hi s (Ioo_subset_Icc_self hs)).2
  rw [he,sub_zero] at hg
  have hh : H 0 < H z.2 := by
    have hgt := (lt_div_iff₀ ht).mp hg
    rw [zero_mul] at hgt
    exact sub_pos.mp hgt
  have hh₀ : H 0 = h z.1.1 := by unfold H; rw [hz.1]
  rw [hh₀] at hh
  exact h₀.trans_lt hh

end BoundaryArea.LC
