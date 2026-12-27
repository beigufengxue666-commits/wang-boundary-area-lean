import BoundaryArea.Fan
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! 从指数映射在正规坐标下的微分推出 Fan.Charts 的两项结论。 -/
noncomputable section
open Filter Topology Set Metric
namespace BoundaryArea.Rigidity

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {F : E → Y} {x : E}

theorem distortion {f : E → E} {L : E ≃ₗᵢ[ℝ] E}
    (hd : HasFDerivAt f (L.toContinuousLinearEquiv : E →L[ℝ] E) x)
    {R : ℝ} (hr : 1 < R) :
    ∀ᶠ z in 𝓝 x, dist (f z) (f x) ≤ R * dist z x ∧
       dist z x ≤ R * dist (f z) (f x) := by
  have hp : 0 < R := zero_lt_one.trans hr
  have ht := hasFDerivAt_iff_tendsto.mp hd
  filter_upwards [ht.eventually (gt_mem_nhds
    (show 0 < (R-1)/R from div_pos (sub_pos.mpr hr) hp))] with z hz
  by_cases he : z = x
  · simp [he]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  change ‖z-x‖⁻¹ * ‖f z-f x-L (z-x)‖ < (R-1)/R at hz
  rw [inv_mul_lt_iff₀ hn,← mul_div_assoc,lt_div_iff₀ hp] at hz
  have h := abs_norm_sub_norm_le (f z - f x) (L (z-x))
  rw [L.norm_map] at h
  have hh := abs_le.mp h
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hh.2 hp.le
    have h₂ := mul_nonneg (sq_nonneg (R-1)) hn.le
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,h₂,hz]
  · linarith only [hz,mul_le_mul_of_nonneg_left hh.1 hp.le]

omit [NormedSpace ℝ E] in
theorem inverse_of_chart (P : OpenPartialHomeomorph E Y) (hp : x ∈ P.source)
    (he : F =ᶠ[𝓝 x] P) {V : Set E} (hV : V ∈ 𝓝 x) : Nonempty (InverseChart V F x) := by
  have h₀ := he.eq_of_nhds
  have ht : Tendsto P.symm (𝓝 (F x)) (𝓝 x) := by
    rw [h₀]
    simpa only [P.left_inv hp] using (P.symm.continuousAt (P.map_source hp)).tendsto
  have hg : ∀ᶠ y in 𝓝 (F x), P.symm y ∈ V ∧ F (P.symm y) = y ∧ ContinuousAt P.symm y := by
    have hy : P.target ∈ 𝓝 (F x) := by rw [h₀]; exact P.open_target.mem_nhds (P.map_source hp)
    filter_upwards [ht.eventually (eventually_mem_set.mpr hV),ht.eventually he,hy] with y hv hy' hm
    exact ⟨hv,hy'.trans (P.right_inv hm),P.symm.continuousAt hm⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg
  refine ⟨⟨P.symm,r,hr,fun y hy => (hs hy).2.2.continuousWithinAt,
    fun _ hy => (hs hy).1,fun _ hy => (hs hy).2.1,?_⟩⟩
  have h : ∀ᶠ z in 𝓝 x, P.symm (F z) = z := by
    filter_upwards [he,P.open_source.mem_nhds hp] with z hz hs'
    rw [hz,P.left_inv hs']
  exact h.filter_mono nhdsWithin_le_nhds

variable [CompleteSpace E]

/-- 正规坐标只要求到中心的距离表达式，无需保持任意两点间的距离。 -/
def ChartDifferential (F : E → Y) (x : E) : Prop :=
  ∃ (φ : OpenPartialHomeomorph Y E) (L : E ≃ₗᵢ[ℝ] E), F x ∈ φ.source ∧
    (∀ᶠ q in 𝓝 (F x), dist (φ q) (φ (F x)) = dist q (F x)) ∧
    HasStrictFDerivAt (φ ∘ F) (L.toContinuousLinearEquiv : E →L[ℝ] E) x

theorem ChartDifferential.inverse (h : ChartDifferential F x) (hc : ContinuousAt F x)
    {V : Set E} (hv : V ∈ 𝓝 x) : Nonempty (InverseChart V F x) := by
  obtain ⟨φ,L,hm,_,hd⟩ := h
  let P := hd.toOpenPartialHomeomorph (φ ∘ F)
  refine inverse_of_chart (P.trans φ.symm) ⟨hd.mem_toOpenPartialHomeomorph_source,
    φ.map_source hm⟩ ?_ hv
  filter_upwards [hc.preimage_mem_nhds (φ.open_source.mem_nhds hm)] with z hz
  exact (φ.left_inv hz).symm

omit [CompleteSpace E] in
theorem ChartDifferential.estimates (h : ChartDifferential F x) {D : Set E}
    (hc : ContinuousWithinAt F D x) {R : ℝ} (hr : 1 < R) :
    ∀ᶠ z in 𝓝[D] x, dist (F z) (F x) ≤ R * dist z x ∧ dist z x ≤ R * dist (F z) (F x) := by
  obtain ⟨φ,L,_,he,hd⟩ := h
  filter_upwards [(distortion (L := L) hd.hasFDerivAt hr).filter_mono nhdsWithin_le_nhds,
    hc.tendsto.eventually he] with z hz he'
  simp only [Function.comp_apply,he'] at hz
  exact hz

omit [MetricSpace Y] in
/-- 极点处允许通过延拓定义坐标表示，最短域 D 外不要求 F 和该表示一致。 -/
theorem pole_injective {D : Set E} {G : E → E} {L : E ≃L[ℝ] E} {u : Y → E}
    (hd : HasStrictFDerivAt G (L : E →L[ℝ] E) 0)
    (he : ∀ᶠ z in 𝓝[D] (0:E), G z = u (F z)) :
    ∃ V ∈ 𝓝 (0:E), InjOn F (D ∩ V) := by
  let P := hd.toOpenPartialHomeomorph G
  have hp : P.source ∈ 𝓝 (0:E) := P.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  rw [eventually_nhdsWithin_iff] at he
  refine ⟨P.source ∩ {z | z ∈ D → G z = u (F z)},inter_mem hp he,?_⟩
  intro a ha b hb hf
  apply P.injOn ha.2.1 hb.2.1
  change G a = G b
  rw [ha.2.2 ha.1,hb.2.2 hb.1,hf]

section
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]

theorem Fan.charts_of_differential (f : Fan A Y)
    (h : ∀ x ∈ f.D ∩ f.K, f.F x ∈ f.O → ChartDifferential f.F x) : f.Charts := by
  constructor
  · intro z hz ho R hr
    exact (h z hz ho).estimates (f.cont z hz.1) hr
  · intro V hv hs z hz hk ho
    have hn := hv.mem_nhds hz
    exact (h z ⟨hs hz,hk⟩ ho).inverse
      ((f.cont z (hs hz)).continuousAt (mem_of_superset hn hs)) hn

end
end BoundaryArea.Rigidity
