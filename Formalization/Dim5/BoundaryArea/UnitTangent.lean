import BoundaryArea.SoftNorm

/-! 线性上界取等时的微分判据。只假定曲线连续、以单位速度预算前进。 -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Form E}

theorem Positive.coercive [FiniteDimensional ℝ E] (h : Positive G) :
    ∃ k : ℝ, 0 < k ∧ ∀ w, (k * ‖w‖)^2 ≤ G w w := by
  have hu : ∀ᶠ k in 𝓝 (0:ℝ), ∀ w ∈ sphere (0:E) 1, k^2 < G w w := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    have hw' : w ≠ 0 := by intro he; simp [he] at hw
    have hc : ContinuousAt (fun p : ℝ × E => G p.2 p.2 - p.1^2) (0,w) :=
      (((G.continuous.comp continuous_snd).clm_apply continuous_snd).sub
        (continuous_fst.pow 2)).continuousAt
    have hp : 0 < G w w - (0:ℝ)^2 := by simpa using h.pos w hw'
    exact (hc.eventually (eventually_gt_nhds hp)).mono fun _ he => sub_pos.mp he
  obtain ⟨k,hk,hk'⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨k,hk',fun w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hn := norm_pos_iff.mpr hw
  have hh := hk (‖w‖⁻¹ • w) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  field_simp at hh
  rw [mul_pow]
  nlinarith only [hh]

theorem unit_error (h : Positive G) {u v : E} (hv : G v v = 1) {t : ℝ}
    (hu : G u u ≤ t^2) :
    G (u - t • v) (u - t • v) ≤ 2 * |t| * |t - G u v| := by
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,h.symm v u,hv]
  have hh : t * (t - G u v) ≤ |t| * |t - G u v| := by
    rw [← abs_mul]
    exact le_abs_self _
  linarith only [hu,hh]

theorem unit_tangent [FiniteDimensional ℝ E] (h : Positive G)
    {t : ℝ} {v : E} (hv : G v v = 1) {F : E → ℝ}
    (hf : HasFDerivAt F (G v) 0)
    {u : ℝ → E} (hc : ContinuousAt u t) (hz : u t = 0)
    (he : ∀ᶠ s in 𝓝 t, F (u s) = s ∧ G (u s) (u s) ≤ (s-t)^2) :
    HasDerivAt u v t := by
  obtain ⟨k,hk,hb⟩ := h.coercive
  have h₀ := he.self_of_nhds.1
  rw [hz] at h₀
  have ht : Tendsto u (𝓝 t) (𝓝 0) := by simpa only [hz] using hc.tendsto
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := k^3 * ε^2 / 2
  have hd : 0 < δ := by unfold δ; positivity
  have ha := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf) hd
  filter_upwards [he,ht.eventually ha] with s hs hu
  simp only [zero_add,h₀,hs.1,Real.norm_eq_abs,h.symm v (u s)] at hu
  simp only [hz,sub_zero,Real.norm_eq_abs]
  have h₁ : k * ‖u s‖ ≤ |s-t| := by
    have hm := (hb _).trans hs.2
    nlinarith only [hm,sq_abs (s-t),abs_nonneg (s-t)]
  have h₂ : |s-t-G (u s) v| ≤ k^2 * ε^2 / 2 * |s-t| := by
    apply hu.trans
    calc
      _ = k^2 * ε^2 / 2 * (k * ‖u s‖) := by unfold δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₃ := ((hb _).trans (unit_error h hv hs.2)).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply le_of_mul_le_mul_left _ hk
  apply le_of_sq_le_sq _ (by positivity)
  exact h₃.trans_eq (by ring)

end BoundaryArea.LC
