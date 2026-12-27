import BoundaryArea.SliceGain

/-! 同时选择小截面与逼近 1 的下界，得到方向空间的积分不等式和等号条件。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {D L b : S → ℝ}

/-- 只在正则方向并且内移量小于 L²/K 时要求构造截面交点。 -/
def Slices (μ : Measure S) (D L b : S → ℝ) : Prop :=
  ∃ K > 0, (∀ x, 0 < D x → L x ≤ K*b x) ∧
    ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ J : S → ℝ, Measurable J ∧ Integrable J μ ∧
        (∫ x, J x ∂μ) ≤ (∫ x, D x ∂μ) ∧
        ∀ x, 0 ≤ J x ∧ (0 < D x → K*r < (L x)^2 →
          ∃ t a, Hit (D x) (L x) (b x) r k K (J x) t a)

theorem small_steps {P : ℝ → ℝ → Prop}
    (h : ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ), P k r) :
    ∃ k r : ℕ → ℝ, Tendsto k atTop (𝓝 1) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, 0 < k n ∧ 0 < r n ∧ P (k n) (r n) := by
  obtain ⟨u,_,H,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let k := fun n => 1/(1+u n)
  have hk (n) : k n ∈ Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr (by linarith [H n]),(div_lt_one (by linarith [H n])).mpr (by linarith [H n])⟩
  have h₁ (n) : ∃ r ∈ Ioo 0 (u n), P (k n) r :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (H n))).and (h _ (hk n))).exists
  choose r hr hr' using h₁
  refine ⟨k,r,?_,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hr i).1.le) (fun i => (hr i).2.le),fun n => ⟨(hk n).1,(hr n).1,hr' n⟩⟩
  simpa only [add_zero,div_one] using
    (tendsto_const_nhds (x:=(1:ℝ))).div (tendsto_const_nhds (x:=(1:ℝ)) |>.add ht) (by norm_num)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem Slices.estimate {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {D L b : S → ℝ} (H : Slices μ D L b)
    (hmD : Measurable D) (hiD : Integrable D μ) (hn : ∀ x, 0 ≤ D x)
    (h : ∀ x, 0 < D x → 0 < L x ∧ 0 < b x ∧ b x ≤ 1 ∧ D x * b x ≤ L x ^ 3) :
    (∫ x, D x ∂μ) ≤ 2 * μ.real univ ∧
    ((∫ x, D x ∂μ) = 2 * μ.real univ →
      ∀ᵐ x ∂μ, 0 < D x ∧ L x = 2*b x ∧ D x * b x = L x ^ 3) := by
  obtain ⟨K,hK,hs,h₀⟩ := H
  obtain ⟨k,r,hk,hr,h₁⟩ := small_steps h₀
  have hp n := (h₁ n).2.1
  choose J hm hi ha he using fun n => (h₁ n).2.2
  let g := fun x => gain (D x) (L x) (b x)
  have hb (n) : ∀ᵐ x ∂μ, -(6*K^2+4) ≤ (J n x - D x)/r n := by
    apply Eventually.of_forall
    intro x
    by_cases hd : 0 < D x
    · obtain ⟨hL,hb',hu,hD⟩ := h x hd
      exact uniform_loss hd.le hL hb' hu hD (hs x hd) (hp n) (h₁ n).1.le
        (he n x).1 ((he n x).2 hd)
    · rw [le_antisymm (le_of_not_gt hd) (hn x),sub_zero]
      exact (neg_nonpos.mpr (by positivity)).trans (div_nonneg (he n x).1 (hp n).le)
  have hg : ∀ᵐ x ∂μ, 2 * D x - 4 ≤ g x ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (g x)) ∧
        ∀ᶠ n in atTop, a n ≤ (J n x - D x) / r n := by
    apply Eventually.of_forall
    intro x
    by_cases hd : 0 < D x
    · obtain ⟨hL,hb',hu,hD⟩ := h x hd
      refine ⟨(gain_gap hd.le hL hb' hD).1,_,minor_limit (K:=K) hL hb' hr hk,?_⟩
      have ht : Tendsto (fun n => K*r n) atTop (𝓝 0) := by simpa using hr.const_mul K
      filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hL 2))] with n h'
      obtain ⟨t,a,hh⟩ := (he n x).2 hd h'
      exact hh.minor_le hd.le hb' hu (hp n) (h₁ n).1.le hK.le
    · have he' := le_antisymm (le_of_not_gt hd) (hn x)
      have h' : g x = 0 := by simp [g,gain,he']
      rw [h',he']
      refine ⟨by norm_num,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
      rw [sub_zero];exact div_nonneg (he n x).1 (hp n).le
  obtain ⟨h₃,h₄⟩ := balance hiD (Eventually.of_forall hn) hp
    (by nlinarith [sq_nonneg K]) hm hi ha hb hmD hg
  refine ⟨h₃,fun ha' => ?_⟩
  filter_upwards [h₄ ha'] with x hx
  have hd : 0 < D x := by
    by_contra h'
    have hz := le_antisymm (le_of_not_gt h') (hn x)
    norm_num [g,gain,hz] at hx
  obtain ⟨hL,hb',_,hD⟩ := h x hd
  exact ⟨hd,(gain_gap hd.le hL hb' hD).2 hx⟩

end BoundaryArea.Collar
end
