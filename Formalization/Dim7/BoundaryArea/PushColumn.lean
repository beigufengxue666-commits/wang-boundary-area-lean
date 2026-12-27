import BoundaryArea.PushVariation

/-! 把完整的测地线变分列从固定图送到另一张图，同时保留矩阵元。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g k : E → Form E} {T : E → E} {x : E} {c W : ℝ × ℝ → E} {z : ℝ × ℝ}
    {m : ℕ} {e : Fin m → E} {t : ℝ}

variable {J J' : ℝ → Mat m} {K : Mat m} {j : Fin m}

omit [FiniteDimensional ℝ E] in
theorem Column.congr (h : Column g x J K t j) (he : J' =ᶠ[𝓝 t] J) :
    Column g x J' K t j := by
  obtain ⟨a,b,hx,ho,hc,hd,hf,hj,hk⟩ := h
  refine ⟨a,b,hx,ho,hc,hd,hf,?_,hk⟩
  filter_upwards [hj,he] with s hs hs'
  rw [hs']
  exact hs

theorem Column.push (h : Column g x J K t j) (hp : Pulls T g k x) (hg : MetricAt g x)
    (hk : MetricAt k (T x)) (ht : ContDiffAt ℝ 3 T x) : Column k (T x) J K t j := by
  obtain ⟨a,b,rfl,ho,hc,hd,hf,hj,hK⟩ := h
  let u := fun z => T (a z)
  let B := fun i => pushField T a (b i)
  have hnear : ∀ᶠ z in 𝓝 ((0:ℝ),t), Pulls T g k (a z) ∧ MetricAt g (a z) ∧
      MetricAt k (T (a z)) ∧ ContDiffAt ℝ 3 T (a z) ∧ ContDiffAt ℝ 3 a z := by
    have h₀ : ∀ᶠ y in 𝓝 (a (0,t)), Pulls T g k y := eventually_eventually_nhds.mpr hp
    exact (hc.continuousAt.eventually h₀).and ((hc.continuousAt.eventually hg.eventually).and
      (((ht.comp (0,t) hc).continuousAt.eventually hk.eventually).and
        ((hc.continuousAt.eventually (ht.eventually (by simp))).and (hc.eventually (by simp)))))
  have htime : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 t) (𝓝 (0,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : partialD timeDir u (0,t) = fderiv ℝ T (a (0,t)) (partialD timeDir a (0,t)) :=
    partialD_comp timeDir (ht.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))
  refine ⟨u,B,rfl,?_,ht.comp _ hc,?_,?_,?_,?_⟩
  · rw [he]
    have eq : Fin.cons (fderiv ℝ T (a (0,t)) (partialD timeDir a (0,t))) (fun i => B i (0,t)) =
        (fun i => fderiv ℝ T (a (0,t))
          ((Fin.cons (partialD timeDir a (0,t)) (fun i => b i (0,t)) : Fin (m+1) → E) i)) := by
      funext i
      cases i using Fin.cases <;> simp [B,pushField]
    rw [eq]
    exact hp.ortho ho
  · filter_upwards [hd,hnear] with y hy hn
    obtain ⟨hp',hg',hk',ht',hc'⟩ := hn
    exact hp'.straight hg' hk' (ht'.of_le (by norm_num)) (hc'.of_le (by norm_num)) hy
  · intro i
    filter_upwards [hf i,htime.eventually hnear] with s hs hn
    obtain ⟨hp',hg',hk',ht',hc'⟩ := hn
    have ha := hc'.differentiableAt (by norm_num)
    have hb := ht'.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)
    refine ⟨pushField_diff hb ha hs.1,?_⟩
    exact (hp'.parametric hg' hk' hb ha hs.1 timeDir).trans (by rw [hs.2,map_zero])
  · filter_upwards [hj,htime.eventually hnear] with s hs hn
    obtain ⟨hp',_,_,ht',hc'⟩ := hn
    refine ⟨hp'.ortho hs.1,?_⟩
    unfold u B pushField
    rw [partialD_comp varDir (ht'.differentiableAt (by norm_num))
      (hc'.differentiableAt (by norm_num)),hs.2]
    simp only [assemble,map_sum,map_smul]
  · rw [he,hK]
    exact hp.section_eq hg hk ht _

end BoundaryArea.LC
