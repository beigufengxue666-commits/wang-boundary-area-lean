import BoundaryArea.ScaledImplicit

/-! 在一个共同邻域上反演。所用的邻域与求导阶数无关。 -/
noncomputable section
set_option maxHeartbeats 1900000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]

theorem regular_near {A : E → E} {u : E} {L : E ≃L[ℝ] E}
    (h : ContDiffAt ℝ 1 A u) (hd : HasFDerivAt A (L : E →L[ℝ] E) u) :
    ∀ᶠ y in 𝓝 u, ∃ D : E ≃L[ℝ] E, HasFDerivAt A (D : E →L[ℝ] E) y := by
  have hc := (h.fderiv_right (m:=0) (by norm_num)).continuousAt
  have hu : fderiv ℝ A u ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) := ⟨L,hd.fderiv.symm⟩
  filter_upwards [hc.eventually (eventually_mem_set.mpr (ContinuousLinearEquiv.isOpen.mem_nhds hu)),
    h.eventually (by simp)] with y hy hh
  obtain ⟨D,hD⟩ := hy
  refine ⟨D,?_⟩
  rw [hD]
  exact (hh.differentiableAt le_rfl).hasFDerivAt

theorem recover_smooth {A : E → E} {y b : F → E} {x : F} {L : E ≃L[ℝ] E}
    (h : ContDiffAt ℝ ∞ A (y x)) (hd : HasFDerivAt A (L : E →L[ℝ] E) (y x))
    (hb : ContDiffAt ℝ ∞ b x) (hy : ContinuousAt y x)
    (he : ∀ᶠ z in 𝓝 x, b z = A (y z)) : ContDiffAt ℝ ∞ y x := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let e := h.toOpenPartialHomeomorph A hd hn
  have hi : ContDiffAt ℝ ∞ e.symm (A (y x)) := h.to_localInverse hd hn
  rw [← he.self_of_nhds] at hi
  apply (hi.comp x hb).congr_of_eventuallyEq
  filter_upwards [he,hy.preimage_mem_nhds (e.open_source.mem_nhds
    (h.mem_toOpenPartialHomeomorph_source hd hn))] with z hz hz'
  exact ((congrArg e.symm hz).trans (e.left_inv hz')).symm

theorem scaled_smooth_near {A : E → E} {u : E} {t : F → ℝ} {b y : F → E} {x : F}
    (h : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ A v)
    (ht : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ t z) (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z)
    (h₀ : t x = 0) (hu : b x = u) (hy : Tendsto y (𝓝 x) (𝓝 u))
    (he : ∀ᶠ z in 𝓝 x, y z = b z + t z • A (y z)) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ y z := by
  let P := fun z => (t z,y z)
  let B := fun z => (t z,b z + t z • A u)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hd := h.self_of_nhds.of_le hn
  have hc : ContDiffAt ℝ 1 y x := scaled_implicit le_rfl hd
    (ht.self_of_nhds.of_le hn) (hb.self_of_nhds.of_le hn) h₀ hu hy he
  have hr : ContDiffAt ℝ 1 (shifted A u) (0,u) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul
      ((hd.comp _ contDiffAt_snd).sub contDiffAt_const)))
  have hi := regular_near hr (shifted_deriv (hd.differentiableAt le_rfl))
  have hp : Tendsto P (𝓝 x) (𝓝 (0,u)) :=
    (show Tendsto t (𝓝 x) (𝓝 0) by rw [← h₀]; exact ht.self_of_nhds.continuousAt).prodMk_nhds hy
  have heq : ∀ᶠ z in 𝓝 x, B z = shifted A u (P z) := by
    filter_upwards [he] with z hz
    have hsub : y z - t z • A (y z) = b z := sub_eq_iff_eq_add.mpr hz
    unfold B P shifted
    dsimp only
    rw [smul_sub,sub_sub_eq_add_sub,add_sub_right_comm,hsub]
  filter_upwards [hp.eventually hi,hy.eventually h,ht,hb,hc.eventually (by simp),
    eventually_eventually_nhds.mpr heq] with z hz ha ht' hb' hc' hh
  obtain ⟨L,hL⟩ := hz
  have hs : ContDiffAt ℝ ∞ (shifted A u) (P z) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul
      ((ha.comp (P z) contDiffAt_snd).sub contDiffAt_const)))
  have hB : ContDiffAt ℝ ∞ B z := ht'.prodMk (hb'.add (ht'.smul contDiffAt_const))
  have hP : ContinuousAt P z := ht'.continuousAt.prodMk_nhds hc'.continuousAt
  exact (recover_smooth hs hL hB hP hh).snd

end BoundaryArea.LC.IVP
