import Eight.Limit

/-! 仅要求检验积分有可积的下界。各点选择的正交基无需可测。 -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace BoundaryArea.Collar

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem limit_from_below {s : X → ℝ} {S Q : ℕ → X → ℝ} {K : ℝ}
    (hi : Integrable s μ)
    (hq : ∀ n, Integrable (Q n) μ)
    (h₁ : ∀ n x, Q n x ≤ S n x) (h₂ : ∀ n x, S n x ≤ K)
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (s x)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ n, r n ≤ ∫ x, Q n x ∂μ) : 0 ≤ ∫ x, s x ∂μ := by
  let R := fun n x => max 0 (Q n x - s x)
  have hR (n) : Integrable (R n) μ := (integrable_const (0:ℝ)).sup ((hq n).sub hi)
  have hb (n) : ∀ᵐ x ∂μ, ‖R n x‖ ≤ |K| + |s x| := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ R n x)]
    refine max_le (by positivity) ?_
    rw [sub_eq_add_neg]
    exact add_le_add (((h₁ n x).trans (h₂ n x)).trans (le_abs_self _)) (neg_le_abs _)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 0) := by
    filter_upwards [hs] with x hx
    have h : Tendsto (fun n => max 0 (S n x - s x)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=(0:ℝ))).max (hx.sub_const (s x))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => le_max_left _ _) (fun n => max_le_max le_rfl (sub_le_sub (h₁ n x) le_rfl))
  have he := tendsto_integral_of_dominated_convergence (fun x => |K| + |s x|)
    (fun n => (hR n).aestronglyMeasurable) ((integrable_const _).add hi.abs) hb ht
  rw [integral_zero] at he
  have hu : ∀ n, r n - (∫ x, R n x ∂μ) ≤ ∫ x, s x ∂μ := by
    intro n
    rw [sub_le_iff_le_add,← integral_add hi (hR n)]
    refine (hp n).trans (integral_mono (hq n) (hi.add (hR n)) fun x => ?_)
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  simpa using le_of_tendsto (hr.sub he) (Eventually.of_forall hu)

theorem tested_of_lower {f e : X → ℝ} {F E : ℕ → X → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (he : ∀ᵐ x ∂μ, Tendsto (fun i => E i x) atTop (𝓝 (e x)))
    (hem : AEStronglyMeasurable e μ)
    {B K : ℝ} (hp : ∀ i x, ‖F i x‖ ≤ B) (hq : ∀ i x, ‖E i x‖ ≤ K)
    (hl : ∀ n (ε : ℝ), 0 < ε → ∃ Q : X → ℝ, Integrable Q μ ∧
      (∀ x, Q x ≤ Score μ (F n) (E n) x) ∧ -ε ≤ ∫ x, Q x ∂μ) : Tested μ f e := by
  have hb : Integrable (fun _ : X => B) μ := integrable_const B
  have hpb i : ∀ᵐ x ∂μ, ‖F i x‖ ≤ B := Eventually.of_forall (hp i)
  have hn := tendsto_integral_of_dominated_convergence (fun _ => B) hm hb hpb hf
  have hmean : Tendsto (fun i => avg μ (F i)) atTop (𝓝 (avg μ f)) := hn.div_const _
  have hfi : Integrable f μ := ⟨aestronglyMeasurable_of_tendsto_ae _ hm hf,
    hasFiniteIntegral_of_dominated_convergence hb.2 hpb hf⟩
  have hei : Integrable e μ := ⟨hem,hasFiniteIntegral_of_dominated_convergence
    (integrable_const K).2 (fun i => Eventually.of_forall (hq i)) he⟩
  have hv : Integrable (fun x => (f x - avg μ f)^2) μ := by
    refine Integrable.mono' (integrable_const ((B+‖avg μ f‖)^2))
      ((hfi.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) ?_
    filter_upwards [hf] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (le_of_tendsto hx.norm (Eventually.of_forall fun i => hp i x)) le_rfl)) _
  have hi : Integrable (Score μ f e) μ := hei.sub (hv.const_mul _)
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  choose Q hQ h₁ h₂ using (fun n => hl n (ε n) (by unfold ε; positivity))
  have hr : Tendsto (fun n => -ε n) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.neg
  refine ⟨hfi,hi,limit_from_below (K:=K) hi hQ h₁ ?_ ?_ hr h₂⟩
  · intro i x
    exact (sub_le_self (E i x) (show 0 ≤ 7 * (F i x - avg μ (F i))^2 by positivity)).trans ((le_abs_self _).trans (hq i x))
  filter_upwards [hf,he] with x hx hy
  exact hy.sub (tendsto_const_nhds.mul ((hx.sub hmean).pow 2))

end BoundaryArea.Collar
end
