import BoundaryArea.MetricArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! 正交坐标下的严格微分给出两点距离的一致控制。 -/
noncomputable section
open Set MeasureTheory Function Filter Topology Metric
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smaller {K : ℝ≥0} (hk : 1 < K) : ∃ r : ℝ≥0, 1 < r ∧ r*r ≤ K := by
  have ht : Tendsto (fun r : ℝ≥0 => r*r) (𝓝[>] 1) (𝓝 1) := by
    have hi : Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_mul] using hi.mul hi
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually
    (gt_mem_nhds hk))).exists.imp fun _ h => ⟨h.1,le_of_lt h.2⟩

theorem strict_identity {G : E → E} {x : E} (hg : HasStrictFDerivAt G (1 : E →L[ℝ] E) x)
    {r : ℝ≥0} (hr : 1 < r) : ∃ U ∈ 𝓝 x, Between r U G id := by
  have hr' : (1:ℝ) < r := hr
  have hp : (0:ℝ) < r := zero_lt_one.trans hr'
  let c : ℝ≥0 := ⟨((r:ℝ)-1)/r,(div_pos (sub_pos.mpr hr') hp).le⟩
  obtain ⟨U,hu,h⟩ := hg.approximates_deriv_on_nhds (c:=c)
    (Or.inr (show 0 < c from div_pos (sub_pos.mpr hr') hp))
  refine ⟨U,hu,?_⟩
  intro a ha b hb
  have ht := h a ha b hb
  change ‖G a - G b - (a-b)‖ ≤ ((r:ℝ)-1)/r * ‖a-b‖ at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at ht
  have hd := abs_le.mp (abs_norm_sub_norm_le (G a-G b) (a-b))
  simp only [id_eq,dist_eq_norm]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [ht,mul_le_mul_of_nonneg_left hd.2 hp.le,
      mul_nonneg (sq_nonneg ((r:ℝ)-1)) (norm_nonneg (a-b))]
  · linarith only [ht,mul_le_mul_of_nonneg_left hd.1 hp.le]

def OrthogonalChart (P : X → E) (x : X) : Prop :=
  ContinuousAt P x ∧ ∀ K : ℝ≥0, 1 < K → ∃ U ∈ 𝓝 x, Between K U P id

theorem coordinate_bound {K : ℝ≥0} (hk : 1 < K) {x : X} {F : X → Y}
    {P : X → E} {Q : Y → E} {L : E →L[ℝ] E} {G : E → E}
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    (hf : ContinuousAt F x) (he : ∀ᶠ y in 𝓝 x, Q (F y) = G (L (P y)))
    (hg : HasStrictFDerivAt G (1 : E →L[ℝ] E) (L (P x))) :
    ∃ U ∈ 𝓝 x, Between K U P id ∧ Between K U F (L ∘ P) := by
  obtain ⟨r,hr,hrk⟩ := smaller hk
  obtain ⟨A,ha,hA⟩ := hp.2 K hk
  obtain ⟨B,hb,hB⟩ := hq.2 r hr
  obtain ⟨C,hc,hC⟩ := strict_identity hg hr
  have hm := (L.continuous.continuousAt.comp hp.1).preimage_mem_nhds hc
  have hn := inter_mem ha (inter_mem (hf.preimage_mem_nhds hb) (inter_mem hm he))
  refine ⟨_,hn,fun a ha b hb => hA a ha.1 b hb.1,?_⟩
  intro a ha b hb
  have hy := hB (F a) ha.2.1 (F b) hb.2.1
  have hz := hC (L (P a)) ha.2.2.1 (L (P b)) hb.2.2.1
  have he₁ : Q (F a) = G (L (P a)) := ha.2.2.2
  have he₂ : Q (F b) = G (L (P b)) := hb.2.2.2
  simp only [id_eq] at hy hz
  rw [he₁,he₂] at hy
  have combine (u v w : ℝ) (hw : 0 ≤ w) (h₁ : u ≤ r*v) (h₂ : v ≤ r*w) : u ≤ K*w := by
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (NNReal.coe_nonneg _))
    rw [← mul_assoc] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right (show (r:ℝ)*r ≤ K from hrk) hw)
  exact ⟨combine _ _ _ dist_nonneg hy.2 hz.1,combine _ _ _ dist_nonneg hz.2 hy.1⟩

end BoundaryArea.MetricVolume
