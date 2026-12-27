import BoundaryArea.GenuineEndpoint

/-! 内移截面的面积差商、Fatou 下界与取等。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

/-- 在方向空间上直接比较内移截面的面积。极限下界 g 不要求可测。
等号时结论也是逐方向的，这使反向角无需联合可测。 -/
theorem balance {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {D g : S → ℝ} {J : ℕ → S → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hD : Integrable D μ) (hd : ∀ᵐ x ∂μ, 0 ≤ D x)
    (hp : ∀ n, 0 < r n) (hC : 4 ≤ C)
    (hm : ∀ n, Measurable (J n)) (hi : ∀ n, Integrable (J n) μ)
    (ha : ∀ n, (∫ x, J n x ∂μ) ≤ ∫ x, D x ∂μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, -C ≤ (J n x - D x) / r n)
    (hmD : Measurable D)
    (hg : ∀ᵐ x ∂μ, 2 * D x - 4 ≤ g x ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (g x)) ∧
        ∀ᶠ n in atTop, a n ≤ (J n x - D x) / r n) :
    (∫ x, D x ∂μ) ≤ 2 * μ.real univ ∧
    ((∫ x, D x ∂μ) = 2 * μ.real univ → ∀ᵐ x ∂μ, g x = 2 * D x - 4) := by
  let f := fun n x => (J n x - D x) / r n + C
  let P := fun n x => ENNReal.ofReal (f n x)
  let B := fun x => 2 * D x - 4 + C
  let Q := fun x => ENNReal.ofReal (B x)
  let T := fun x => liminf (fun n => P n x) atTop
  have hP (n : ℕ) : Measurable (P n) :=
    ((((hm n).sub hmD).div_const (r n)).add_const C).ennreal_ofReal
  have hT : Measurable T := Measurable.liminf hP
  have hu (n : ℕ) : (∫⁻ x, P n x ∂μ) ≤ ENNReal.ofReal (μ.real univ * C) := by
    have hv : Integrable (fun x => (J n x - D x) / r n) μ := ((hi n).sub hD).div_const (r n)
    have hF : Integrable (f n) μ := hv.add (integrable_const C)
    have hn : 0 ≤ᵐ[μ] f n := (hb n).mono fun _ h => neg_le_iff_add_nonneg.mp h
    unfold P
    rw [← ofReal_integral_eq_lintegral_ofReal hF hn]
    apply ENNReal.ofReal_le_ofReal
    unfold f
    rw [integral_add hv (integrable_const C),integral_div,integral_sub (hi n) hD,integral_const,
      smul_eq_mul]
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha n)) (hp n).le)
  have hl : (∫⁻ x, T x ∂μ) ≤ ENNReal.ofReal (μ.real univ * C) :=
    (lintegral_liminf_le' (fun n => (hP n).aemeasurable)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hu).frequently)
  have hk : ∀ᵐ x ∂μ, ENNReal.ofReal (g x + C) ≤ T x := by
    filter_upwards [hg] with x hx
    obtain ⟨a,ha',hb'⟩ := hx.2
    rw [← (ENNReal.tendsto_ofReal (ha'.add_const C)).liminf_eq]
    exact liminf_le_liminf (hb'.mono fun n h => ENNReal.ofReal_le_ofReal (add_le_add_right h C))
  have hQ : Q ≤ᵐ[μ] T := by
    filter_upwards [hk,hg] with x hx hy
    exact (ENNReal.ofReal_le_ofReal (add_le_add_right hy.1 C)).trans hx
  have hn : 0 ≤ᵐ[μ] B := by
    filter_upwards [hd] with x hx
    change 0 ≤ 2 * D x - 4 + C
    linarith
  have ih : Integrable (fun x => 2 * D x - 4) μ := (hD.const_mul 2).sub (integrable_const (4:ℝ))
  have hI : Integrable B μ := ih.add (integrable_const C)
  have hB : (∫⁻ x, Q x ∂μ) =
      ENNReal.ofReal (2 * (∫ x, D x ∂μ) - μ.real univ * 4 + μ.real univ * C) := by
    unfold Q
    rw [← ofReal_integral_eq_lintegral_ofReal hI hn]
    unfold B
    rw [integral_add ih (integrable_const C),integral_sub (hD.const_mul 2) (integrable_const (4:ℝ)),
      integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  have h₁ := (lintegral_mono_ae hQ).trans hl
  rw [hB,ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg (by linarith))] at h₁
  refine ⟨by linarith,fun he => ?_⟩
  have h₂ : Q =ᵐ[μ] T := ae_eq_of_ae_le_of_lintegral_le hQ (by rw [hB];exact ENNReal.ofReal_ne_top)
    hT.aemeasurable (hl.trans (by rw [hB,he];ring_nf;exact le_rfl))
  filter_upwards [hk,h₂,hn,hg] with x hx he' hn' hg'
  have hh : g x + C ≤ B x :=
    (ENNReal.ofReal_le_ofReal_iff hn').mp (hx.trans_eq he'.symm)
  unfold B at hh
  exact le_antisymm (by linarith) hg'.1

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open MetricVolume Function
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Y} {D : X → ℝ} {R : Set X} {μ : Measure X} {ν : Measure Y}

omit [MetricSpace X] [MetricSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem total_mass [IsFiniteMeasure ν]
    (hF : Measurable F) (hD : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (he : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x))) :
    Integrable D μ ∧ (∫ x, D x ∂μ) = ν.real univ := by
  have hw : (∫⁻ x, ENNReal.ofReal (D x) ∂μ) = ν univ := by
    rw [he,Measure.map_apply hF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h₀ : 0 ≤ᵐ[μ] D := Eventually.of_forall hn
  have hi : Integrable D μ := ⟨hD.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hw ▸ measure_lt_top _ _)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hw
  exact ⟨hi,by rw [measureReal_def,← hw,ENNReal.toReal_ofReal (integral_nonneg hn)]⟩

theorem transfer [Nonempty X] (d : RegularMap E F D R)
    (he : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hf : ∀ᵐ y ∂ν, y ∈ F '' R) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂ν, ∃ x ∈ R, F x = y ∧ P x := by
  classical
  let z := Classical.choice (inferInstance : Nonempty X)
  let G := fun y => if y ∈ F '' R then invFunOn F R y else z
  have hG (x : X) (hx : x ∈ R) : G (F x) = x := by
    obtain ⟨ha,hb⟩ := invFunOn_pos (mem_image_of_mem F hx)
    simp only [G,if_pos (mem_image_of_mem F hx),d.inj ha hx hb]
  have hm : Measurable G := by
    apply measurable_default (d.open_image d.op Subset.rfl) _ (y:=z)
    · exact fun y hy => if_neg hy
    rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,hG x hx]
    apply tendsto_def.mpr
    intro V hV
    apply mem_of_superset (d.differential.maps x hx (R ∩ V) (inter_mem (d.op.mem_nhds hx) hV))
    rintro _ ⟨u,hu,rfl⟩
    exact show G (F u) ∈ V by rw [hG u hu.1];exact hu.2
  have h₁ : Measure.map G ν = μ.withDensity (fun x => ENNReal.ofReal (D x)) := by
    rw [he,Measure.map_map hm d.mx]
    refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
    apply (ae_withDensity_iff d.mw.ennreal_ofReal).mpr
    apply Eventually.of_forall
    intro x hx
    exact hG x (by by_contra h';simp [d.zero x h'] at hx)
  have h₂ : ∀ᵐ x ∂Measure.map G ν, P x := by
    rw [h₁]
    exact (ae_withDensity_iff d.mw.ennreal_ofReal).mpr (h.mono fun _ hx _ => hx)
  filter_upwards [hf,ae_of_ae_map hm.aemeasurable h₂] with y hy hp
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨x,hx,rfl,by rwa [hG x hx] at hp⟩

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open MetricVolume Module
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : X → Y} {D : X → ℝ} {R U : Set X} {m : ℕ}

theorem slice_mass [IsFiniteMeasure (μH[(m:ℝ)] : Measure Y)]
    (d : RegularMap E F D R) (hd : finrank ℝ E = m) :
    Integrable D ((μH[(m:ℝ)] : Measure X).restrict U) ∧
    (∫ x in U, D x ∂μH[(m:ℝ)]) ≤ (μH[(m:ℝ)] : Measure Y).real univ := by
  haveI := FiniteDimensional.complete ℝ E
  have h₀ (x : X) : 0 ≤ D x := by
    by_cases h : x ∈ R
    · exact (d.pos x h).le
    · exact (d.zero x h).ge
  have hf := d.differential.change.image hd d.mx d.mw.ennreal_ofReal
  obtain ⟨hi,he⟩ := total_mass d.mx d.mw h₀ hf
  have hl := setIntegral_le_integral (s:=U) hi (Eventually.of_forall h₀)
  rw [he,measureReal_def,Measure.restrict_apply_univ] at hl
  exact ⟨hi.integrableOn,hl.trans (measureReal_mono (subset_univ _))⟩

end BoundaryArea.Collar
end
