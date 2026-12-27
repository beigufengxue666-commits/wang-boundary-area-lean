import Eight.Balance

/-! 点对比较的积分形式及其等号条件。 -/

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

theorem compare {T B : Y × Y → ℝ} (mt : Measurable T) (mb : Measurable B)
    (symm : ∀ x y, T (x,y) = T (y,x))
    {F : Y → X → Y} {D b : Y → X → ℝ} {a : X → ℝ} {A : ℝ}
    (mf : ∀ p, Measurable (F p)) (md : ∀ p, Measurable (D p))
    (hn : ∀ p u, 0 ≤ D p u)
    (hpush : ∀ p, ν = Measure.map (F p) (μ.withDensity fun u => ENNReal.ofReal (D p u)))
    (hfull : ∀ p, ∀ᵐ y ∂ν, ∃ u, 0 < D p u ∧ F p u = y)
    (hw : Integrable (fun u => 128*Eighth.w (a u)) μ)
    (ha : ∀ᵐ u ∂μ, a u ∈ Ioc (0:ℝ) 1)
    (he : (∫ u, 128*Eighth.w (a u) ∂μ) = A) (hA : 0 ≤ A)
    (hz : ∀ p, Spectral ν (fun x => T (p,x)) (fun x => B (p,x)))
    (hs : ∀ p w, Slices w μ (D p) (fun u => 2*T (p,F p u)) (b p))
    (h : ∀ p u, 0 < D p u →
      0 < T (p,F p u) ∧ b p u ∈ Ioc (0:ℝ) 1 ∧
      D p u*b p u ≤ (2*T (p,F p u))^7 ∧
      B (p,F p u) = b p u ∧ B (F p u,p) = a u ∧ a u ∈ Ioc (0:ℝ) 1) :
    ν.real univ ≤ A ∧
      (ν.real univ = A → ∀ᵐ p ∂ν, ∀ᵐ u ∂μ, 0 < D p u ∧ T (p,F p u) = a u ∧
        D p u*b p u = (2*T (p,F p u))^7) := by
  let Q := fun z => kernel (T z) (B z.swap) (B z)
  have mq : Measurable Q := kernel_meas mt (mb.comp measurable_swap) mb
  have mg (p) (m : ℝ) : Measurable (fun u => gain (Eighth.radial m) (D p u) (2*T (p,F p u)) (b p u)) := by
    have e : (fun u => gain (Eighth.radial m) (D p u) (2*T (p,F p u)) (b p u)) =
        fun u => gain (Eighth.radial m) (D p u) (2*T (p,F p u)) (B (p,F p u)) := by
      ext u
      rcases (hn p u).eq_or_lt with hh|hh
      · simp [gain,raw,← hh]
      rw [(h p u hh).2.2.2.1]
    rw [e]
    have hm := mf p
    have hd := md p
    simp only [gain,raw,Eighth.radial]
    fun_prop
  choose m mi mn using hz
  have mp (p) : Measurable (fun x => credit (m p) (T (p,x)) (B (p,x))) := by
    unfold credit Eighth.spec
    fun_prop
  have H (p) := pole (mf p) (md p) (hn p) (hpush p) (Q:=fun y => Q (p,y))
    (mq.comp (measurable_const.prodMk measurable_id)) hw ha he (hs p _) (mg p (m p))
    (mp p) (mi p) (mn p)
    (fun u hu => by
      obtain ⟨ht,hb,hD,h₀,h₁,_⟩ := h p u hu
      refine ⟨ht,hb,hD,?_⟩
      simp only [Q,Prod.swap_prod_mk,h₀,h₁,and_self])
  have R (p u) (hu : 0 < D p u) :
      2 ≤ Q (p,F p u) + Q (F p u,p) ∧
      (Q (p,F p u) + Q (F p u,p) = 2 → T (p,F p u) = a u) := by
    obtain ⟨ht,hb,_,h₀,h₁,ha'⟩ := h p u hu
    simp only [Q,Prod.swap_prod_mk,h₀,h₁,← symm p (F p u)]
    rw [add_comm]
    exact kernel_pair ht hb ha'
  have hl (p) : ∀ᵐ y ∂ν, 2 ≤ Q (p,y)+Q (y,p) := by
    filter_upwards [hfull p] with y hy
    obtain ⟨u,hu,rfl⟩ := hy
    exact (R p u hu).1
  have h₀ := joint mq hA (ν:=ν) (fun p => ⟨(H p).1,(H p).2.1,(H p).2.2.1⟩) hl
  refine ⟨h₀.1,fun hq => ?_⟩
  filter_upwards [h₀.2 hq] with p hp
  obtain ⟨e₁,e₂⟩ := hp
  rw [hpush p] at e₂
  have h₁ := (ae_withDensity_iff (md p).ennreal_ofReal).mp
    (ae_of_ae_map (mf p).aemeasurable e₂)
  filter_upwards [(H p).2.2.2 e₁,h₁] with u hu heq
  exact ⟨hu.1,(R p u hu.1).2 (heq (ENNReal.ofReal_pos.mpr hu.1).ne'),hu.2⟩

end BoundaryArea.Collar
end
