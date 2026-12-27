import BoundaryArea.WallSmooth
import BoundaryArea.WallWeights

/-! 对称性逐点保留，正定性由单位球面的紧性传到开邻域。 -/
noncomputable section
set_option maxHeartbeats 2100000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC.Wall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x b : E} {h : E →L[ℝ] ℝ} {S : Set E}

theorem positive_near (hc : ContinuousAt g x) (hp : Positive (g x)) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < g y v v := by
  have ht : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0:E) 1, 0 < g y v v := by
    apply (isCompact_sphere (0:E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro he; simp [he] at hv
    have hh : ContinuousAt (fun z : E × E => g z.1 z.2 z.2) (x,v) :=
      ((hc.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact hh.eventually (eventually_gt_nhds (hp.pos v hn))
  filter_upwards [ht] with y hy
  intro v hv
  have hn := norm_pos_iff.mpr hv
  have he := hy (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact pos_of_mul_pos_right (pos_of_mul_pos_right he (by positivity)) (by positivity)

theorem metric_extension {n : ℕ} (hn : 2 ≤ n) (hu : UniqueDiffOn ℝ S)
    (hs : S = pos h) (hb : h b = 1) (hx : h x = 0)
    (hg : ContDiffWithinAt ℝ n g S x) (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) :
    ∃ G : E → Form E, EqOn G g S ∧ ContDiffAt ℝ n G x ∧ MetricAt G x := by
  subst S
  obtain ⟨a,w,ha,hw⟩ := weights n
  let G := prolong h b a w g
  have he : EqOn G g (pos h) := fun _ hy => inside b a w g hy
  have hd := prolong_smooth hu (fun i => (ha i).le) hb hx hw hg
  have hm : x ∈ pos h := hx.ge
  have hp₀ : Positive (G x) := by rw [he hm]; exact hp.self_of_nhdsWithin hm
  refine ⟨G,he,hd,hd.of_le (by exact_mod_cast hn),?_⟩
  filter_upwards [positive_near hd.continuousAt hp₀,two_sides (fun i => (ha i).le) hb hx hp]
    with y hy ht
  refine ⟨?_,hy⟩
  intro u v
  rcases le_total 0 (h y) with h₁|h₁
  · rw [he (show y ∈ pos h from h₁)]
    exact (ht.1 h₁).symm u v
  change prolong h b a w g y u v = prolong h b a w g y v u
  rw [outside hw b g (show y ∈ neg h from h₁)]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => w i • r) ((ht.2 h₁ i).symm u v)

end BoundaryArea.LC.Wall
