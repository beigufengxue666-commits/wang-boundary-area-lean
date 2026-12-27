import BoundaryArea.StrictVolume

/-! 端点微分在正交坐标中可逆时，用逆函数定理恢复局部开性。 -/
noncomputable section
open Set Metric Filter Function Topology
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → Y} {x : X}

structure Charts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → Y) (x : X) (w : ℝ) where
  P : OpenPartialHomeomorph X E
  Q : OpenPartialHomeomorph Y E
  L : E ≃L[ℝ] E
  src : x ∈ P.source
  dst : F x ∈ Q.source
  hp : OrthogonalChart P x
  hq : OrthogonalChart Q (F x)
  derivative : HasStrictFDerivAt (Q ∘ F ∘ P.symm) (L : E →L[ℝ] E) (P x)
  jac : |(L : E →L[ℝ] E).det| = w

namespace Charts
variable {w : ℝ} (h : Charts E F x w)

theorem normalized : ∃ G : E → E,
    (∀ᶠ y in 𝓝 x, h.Q (F y) = G (h.L (h.P y))) ∧
    HasStrictFDerivAt G (1 : E →L[ℝ] E) (h.L (h.P x)) := by
  refine ⟨(h.Q ∘ F ∘ h.P.symm) ∘ h.L.symm,?_,?_⟩
  · filter_upwards [h.P.open_source.mem_nhds h.src] with y hy
    simp only [Function.comp_apply,h.L.symm_apply_apply,h.P.left_inv hy]
  · have hd := h.derivative
    have he : HasStrictFDerivAt (h.Q ∘ F ∘ h.P.symm) (h.L : E →L[ℝ] E)
        (h.L.symm (h.L (h.P x))) := by rwa [h.L.symm_apply_apply]
    have hc := he.comp (h.L (h.P x)) (h.L.symm.toContinuousLinearMap.hasStrictFDerivAt)
    rwa [show (h.L : E →L[ℝ] E).comp (h.L.symm : E →L[ℝ] E) = 1 by
      ext z; exact h.L.apply_symm_apply z] at hc

include h in
theorem open_at [CompleteSpace E] (hf : ContinuousAt F x) {U : Set X} (hu : U ∈ 𝓝 x) :
    F '' U ∈ 𝓝 (F x) := by
  let J := h.Q ∘ F ∘ h.P.symm
  let V := h.P.symm ⁻¹' (U ∩ F ⁻¹' h.Q.source)
  have hn : V ∈ 𝓝 (h.P x) := by
    refine (h.P.continuousAt_symm (h.P.map_source h.src)).preimage_mem_nhds ?_
    rw [h.P.left_inv h.src]
    exact inter_mem hu (hf.preimage_mem_nhds (h.Q.open_source.mem_nhds h.dst))
  have hl : LinearMap.range (h.L : E →ₗ[ℝ] E) = ⊤ := LinearMap.range_eq_top.mpr h.L.surjective
  have hj : J '' V ∈ 𝓝 (h.Q (F x)) := by
    have he : J (h.P x) = h.Q (F x) := by simp [J,h.P.left_inv h.src]
    rw [← he,← h.derivative.map_nhds_eq_of_surj hl]
    exact image_mem_map hn
  filter_upwards [h.Q.open_source.mem_nhds h.dst,h.hq.1.preimage_mem_nhds hj] with y hy hy'
  obtain ⟨z,hz,hz'⟩ := hy'
  exact ⟨h.P.symm z,hz.1,h.Q.injOn hz.2 hy hz'⟩

end Charts
end BoundaryArea.MetricVolume
