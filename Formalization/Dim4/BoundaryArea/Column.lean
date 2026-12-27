import BoundaryArea.Components

/-! 由平行标架、测地线变分和标架分量，推导矩阵方程的各列。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Matrix Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {c X Y : ℝ × ℝ → E} {t : ℝ} {m : ℕ}

theorem parallel_pairing (h : MetricAt g (c (0,t))) (hc : DifferentiableAt ℝ c (0,t))
    (hx : DifferentiableAt ℝ X (0,t)) (hy : DifferentiableAt ℝ Y (0,t))
    (hp : nabla g c timeDir Y (0,t) = 0) :
    HasDerivAt (fun s => g (c (0,s)) (X (0,s)) (Y (0,s)))
      (g (c (0,t)) (nabla g c timeDir X (0,t)) (Y (0,t))) t := by
  have hd : HasDerivAt (fun s => ((0:ℝ),s)) timeDir t :=
    (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
  have he : HasDerivAt (fun s => pairing g c X Y (0,s))
      (partialD timeDir (pairing g c X Y) (0,t)) t :=
    (pairing_diff h hc hx hy).hasFDerivAt.comp_hasDerivAt t hd
  rw [pairing_rule h hc hx hy,hp,map_zero,add_zero] at he
  exact he

theorem parallel_second (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 2 c (0,t))
    (hx : ContDiffAt ℝ 2 X (0,t))
    (hp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Y (0,s) ∧ nabla g c timeDir Y (0,s) = 0)
    {J V : ℝ → ℝ} {W : ℝ} (hj : ∀ᶠ s in 𝓝 t, J s = g (c (0,s)) (X (0,s)) (Y (0,s)))
    (hd : ∀ s, HasDerivAt J (V s) s) (hv : HasDerivAt V W t) :
    W = g (c (0,t)) (nabla g c timeDir (nabla g c timeDir X) (0,t)) (Y (0,t)) := by
  have ht : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 t) (𝓝 (0,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : V =ᶠ[𝓝 t] fun s => g (c (0,s)) (nabla g c timeDir X (0,s)) (Y (0,s)) := by
    filter_upwards [ht.eventually (hc.continuousAt.eventually h.eventually),
      ht.eventually (hc.eventually (by simp)),ht.eventually (hx.eventually (by simp)),
      hp,eventually_eventually_nhds.mpr hj] with s hg hs hX hy hJ
    exact (hd s).unique ((parallel_pairing hg (hs.differentiableAt (by norm_num))
      (hX.differentiableAt (by norm_num)) hy.1 hy.2).congr_of_eventuallyEq hJ)
  have hy := hp.self_of_nhds
  exact hv.unique ((parallel_pairing h (hc.differentiableAt (by norm_num))
    ((nabla_diff h hc hx timeDir).differentiableAt le_rfl) hy.1 hy.2).congr_of_eventuallyEq he)

def Column (g : E → Form E) (x : E) (J : ℝ → Mat m) (K : Mat m) (t : ℝ) (j : Fin m) : Prop :=
  ∃ (c : ℝ × ℝ → E) (e : Fin m → ℝ × ℝ → E),
    c (0,t) = x ∧
    Ortho (g x) (Fin.cons (partialD timeDir c (0,t)) (fun i => e i (0,t))) ∧
    ContDiffAt ℝ 3 c (0,t) ∧
    (∀ᶠ z in 𝓝 ((0:ℝ),t), nabla g c timeDir (partialD timeDir c) z = 0) ∧
    (∀ i, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (e i) (0,s) ∧ nabla g c timeDir (e i) (0,s) = 0) ∧
    (∀ᶠ s in 𝓝 t, Ortho (g (c (0,s))) (fun i => e i (0,s)) ∧
      partialD varDir c (0,s) = assemble (fun i => e i (0,s)) (fun l => J s l j)) ∧
    K = sectionMatrix g (c (0,t)) (partialD timeDir c (0,t)) (fun i => e i (0,t))

theorem Column.equation {x : E} (hg₀ : MetricAt g x) {J V W : ℝ → Mat m} {K : Mat m} {j : Fin m}
    (h : Column g x J K t j) (hd : ∀ s, MD J (V s) s) (hv : MD V (W t) t) (i : Fin m) :
    W t i j = -(K * J t) i j ∧ Kᵀ = K := by
  obtain ⟨c,e,hx,_,hc,ha,hp,hy,hK⟩ := h
  have hg : MetricAt g (c (0,t)) := by rw [hx]; exact hg₀
  refine ⟨?_,by rw [hK]; exact sectionMatrix_symm hg _ _⟩
  have hj : ∀ᶠ s in 𝓝 t, J s i j = g (c (0,s)) (partialD varDir c (0,s)) (e i (0,s)) := by
    filter_upwards [hy] with s hs
    rw [hs.2]
    exact (ortho_coordinate hs.1 (fun l => J s l j) i).symm
  have hw := parallel_second hg (hc.of_le (by norm_num)) (partialD_two varDir hc)
    (hp i) hj (fun s => hd s i j) (hv i j)
  have he := eq_neg_of_add_eq_zero_left (jacobi hg hc varDir timeDir ha)
  rw [hw,he,hy.self_of_nhds.2]
  change g _ (-tensor g _ _ _ _) _ = _
  rw [map_neg,ContinuousLinearMap.neg_apply,radial_coordinate,← hK]
  rfl

end BoundaryArea.LC
