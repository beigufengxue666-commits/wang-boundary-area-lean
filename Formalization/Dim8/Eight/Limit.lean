import Eight.Balance

/-! 光滑检验函数的极限。用标量能量密度，避免在不同纤维之间搬运梯度。 -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace BoundaryArea.Collar

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def avg (μ : Measure X) (u : X → ℝ) := (∫ x, u x ∂μ) / μ.real univ

theorem centered {f : X → ℝ} (hf : Integrable f μ) (hμ : μ.real univ ≠ 0) :
    (∫ x, (f x - avg μ f) ∂μ) = 0 := by
  rw [integral_sub hf (integrable_const _),integral_const, smul_eq_mul, avg]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ hμ).symm

def Score (μ : Measure X) (f e : X → ℝ) (x : X) :=
  e x - 7*(f x - avg μ f)^2

def Tested (μ : Measure X) (f e : X → ℝ) :=
  Integrable f μ ∧ Integrable (Score μ f e) μ ∧ 0 ≤ ∫ x, Score μ f e x ∂μ

theorem close_test {f e : X → ℝ} {F E : ℕ → X → ℝ}
    (h : ∀ i, Tested μ (F i) (E i))
    (hf : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (he : ∀ᵐ x ∂μ, Tendsto (fun i => E i x) atTop (𝓝 (e x)))
    {K : ℝ}
    (hp : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ K)
    (hq : ∀ i, ∀ᵐ x ∂μ, ‖E i x‖ ≤ K) : Tested μ f e := by
  have hfm := fun i => (h i).1.aestronglyMeasurable
  have hb : Integrable (fun _ : X => K) μ := integrable_const K
  have hn := tendsto_integral_of_dominated_convergence (fun _ => K) hfm hb hp hf
  have hmean : Tendsto (fun i => avg μ (F i)) atTop (𝓝 (avg μ f)) :=
    hn.div_const _
  obtain ⟨B,hB⟩ := hmean.norm.bddAbove_range
  let S := fun i => Score μ (F i) (E i)
  have hs : ∀ᵐ x ∂μ, Tendsto (fun i => S i x) atTop (𝓝 (Score μ f e x)) := by
    filter_upwards [hf,he] with x h₁ h₂
    exact h₂.sub (tendsto_const_nhds.mul ((h₁.sub hmean).pow 2))
  have hsb : ∀ i, ∀ᵐ x ∂μ, ‖S i x‖ ≤ K+7*(K+B)^2 := by
    intro i
    have hi : ‖avg μ (F i)‖ ≤ B := hB (mem_range_self i)
    filter_upwards [hp i,hq i] with x hx hy
    refine (norm_sub_le _ _).trans (add_le_add hy ?_)
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7), norm_pow]
    have hz : ‖F i x - avg μ (F i)‖ ≤ K+B :=
      (norm_sub_le _ _).trans (add_le_add hx hi)
    gcongr
  have hsi : ∀ i, AEStronglyMeasurable (S i) μ :=
    fun i => (h i).2.1.aestronglyMeasurable
  have hss := tendsto_integral_of_dominated_convergence
    (fun _ => K+7*(K+B)^2) hsi (integrable_const _) hsb hs
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hfm hf,
    hasFiniteIntegral_of_dominated_convergence hb.2 hp hf⟩, ?_, ?_⟩
  · exact ⟨aestronglyMeasurable_of_tendsto_ae _ hsi hs,
      hasFiniteIntegral_of_dominated_convergence (integrable_const _).2 hsb hs⟩
  · exact ge_of_tendsto hss (Eventually.of_forall fun i => (h i).2.2)

omit [IsFiniteMeasure μ] in
theorem Tested.spec {f e t b : X → ℝ} (h : Tested μ f e)
    (hf : ∀ᵐ x ∂μ, f x = 1 - 2*t x^2)
    (he : ∀ᵐ x ∂μ, e x = 4*t x^2*(1-b x^2)) : Spectral μ t b := by
  let c := Eighth.scale * (31/2)
  have eq : (fun x => c * Score μ f e x) =ᵐ[μ]
      (fun x => credit (avg μ f) (t x) (b x)) := by
    filter_upwards [hf,he] with x hx hy
    unfold Score
    rw [hx,hy]
    rfl
  refine ⟨avg μ f,(h.2.1.const_mul c).congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_const_mul]
  exact mul_nonneg (by unfold c Eighth.scale; norm_num) h.2.2
end BoundaryArea.Collar
end
