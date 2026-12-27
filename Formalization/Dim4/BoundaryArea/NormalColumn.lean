import BoundaryArea.GaussRadial
import BoundaryArea.TransverseExpand

/-! 由等速变分和正交平行标架的投影定义各列。无须假定变分场没有径向分量。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Matrix Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {g : E → Form E} {x : E} {J : ℝ → Mat m} {K : Mat m}
    {t L : ℝ} {j : Fin m} {c : ℝ × ℝ → E} {e : Fin m → ℝ × ℝ → E} {F : ℝ → ℝ}

theorem column_of_unit (hd : Module.finrank ℝ E = m+1) (ht : t ∈ Ioo 0 L)
    (hF : ContinuousOn F (Icc 0 L)) (ha : F 0 = 0)
    (hl : ∀ s ∈ Ioo 0 L, ∃ (k : E → Form E) (w : ℝ × ℝ → E),
      MetricAt k (w (0,s)) ∧ ContDiffAt ℝ 2 w (0,s) ∧
      nabla k w timeDir (partialD timeDir w) (0,s) = 0 ∧
      F =ᶠ[𝓝 s] radialPair k w ∧
      ∀ᶠ u in 𝓝 (0:ℝ), velocitySquare k w (u,s) = 1)
    (hx : c (0,t) = x) (hc : ContDiffAt ℝ 3 c (0,t))
    (hg : ∀ᶠ z in 𝓝 ((0:ℝ),t), nabla g c timeDir (partialD timeDir c) z = 0)
    (hp : ∀ i, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (e i) (0,s) ∧ nabla g c timeDir (e i) (0,s) = 0)
    (hf : F =ᶠ[𝓝 t] radialPair g c)
    (ho : ∀ᶠ s in 𝓝 t, Ortho (g (c (0,s)))
      (Fin.cons (partialD timeDir c (0,s)) (fun i => e i (0,s))))
    (hj : ∀ᶠ s in 𝓝 t, ∀ i, J s i j = g (c (0,s)) (partialD varDir c (0,s)) (e i (0,s)))
    (hk : K = sectionMatrix g (c (0,t)) (partialD timeDir c (0,t)) (fun i => e i (0,t))) :
    Column g x J K t j := by
  have hz := gauss_radial hF ha hl
  refine ⟨c,e,hx,?_,hc,hg,hp,?_,hk⟩
  · rw [← hx]
    exact ho.self_of_nhds
  filter_upwards [Icc_mem_nhds ht.1 ht.2,hf,ho,hj] with s hs h₁ h₂ h₃
  have h₀ : g (c (0,s)) (partialD varDir c (0,s)) (partialD timeDir c (0,s)) = 0 :=
    h₁.symm.trans (hz s hs)
  refine ⟨transverse_ortho h₂,?_⟩
  simp only [h₃]
  exact transverse_expand hd h₂ h₀

end BoundaryArea.LC
