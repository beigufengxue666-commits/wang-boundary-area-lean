import BoundaryArea.ChartTravel
import BoundaryArea.SoftNorm

/-! 边界点两个严格向内的向量不可能反向，因此短弦严格节省长度。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}


theorem inward_gap {G : Form E} (hp : Positive G) {v w : E} {h : E →L[ℝ] ℝ}
    (hv : 0 < h v) (hw : 0 < h w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : G v v = a^2) (hf : G w w = b^2) :
    G (w-v) (w-v) < (a+b)^2 := by
  have hn : b • v + a • w ≠ 0 := by
    intro hh
    have ht := congrArg h hh
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at ht
    exact (add_pos (mul_pos hb hv) (mul_pos ha hw)).ne' ht
  have hz := hp.pos _ hn
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hp.symm w v,he,hf] at hz
  have ht : 0 < a*b + G v w := by
    suffices 0 < (2*a*b) * (a*b + G v w) from pos_of_mul_pos_right this (by positivity)
    nlinarith only [hz]
  simp only [map_sub,ContinuousLinearMap.sub_apply,hp.symm w v,he,hf]
  linarith only [ht]

variable [IsRiemannianManifold I M]

theorem chord_bound {g : E → Form E} (he : EqOn g (metricIn I p) (range I))
    (hc : ContinuousAt g (extChartAt I p p)) {A B : ℝ → E} {v w : E}
    (ha : HasDerivAt A v 0) (hb : HasDerivAt B w 0)
    (h₀ : A 0 = extChartAt I p p) (h₁ : B 0 = extChartAt I p p)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), A t ∈ range I ∧ B t ∈ range I)
    {R : ℝ} (hR : 0 < R) (hgap : g (extChartAt I p p) (w-v) (w-v) < R^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dist ((extChartAt I p).symm (A t)) ((extChartAt I p).symm (B t)) ≤ t * R := by
  let x := extChartAt I p p
  have ht : ∀ᶠ z in 𝓝 x, z ∈ range I → z ∈ (extChartAt I p).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hc' : ContinuousAt (fun z : E × E => g z.1) (x,w-v) :=
    hc.tendsto.comp (continuous_fst.tendsto (x,w-v))
  have hf : ContinuousAt (fun z : E × E => g z.1 z.2 z.2) (x,w-v) :=
    (hc'.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  obtain ⟨r,hr',hm⟩ := eventually_nhds_iff_ball.mp
    ((hf.eventually (eventually_lt_nhds hgap)).and (continuousAt_fst.eventually ht))
  have hu : Tendsto (fun t : ℝ => t⁻¹ • (B t - A t)) (𝓝[>] 0) (𝓝 (w-v)) := by
    simpa only [zero_add,h₀,h₁,sub_self,sub_zero] using (hb.fun_sub ha).tendsto_slope_zero_right
  have hA : Tendsto A (𝓝[>] 0) (𝓝 x) := by rw [show x = _ from h₀.symm]; exact ha.continuousAt.continuousWithinAt
  have hB : Tendsto B (𝓝[>] 0) (𝓝 x) := by rw [show x = _ from h₁.symm]; exact hb.continuousAt.continuousWithinAt
  filter_upwards [hr,self_mem_nhdsWithin,hA (ball_mem_nhds _ hr'),hB (ball_mem_nhds _ hr'),
    hu (ball_mem_nhds _ hr')] with t ht' hp h₁' h₂' h₃'
  have hp' : 0 < t := hp
  let l := fun s : ℝ => A t + s • (B t - A t)
  have hL (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : l s ∈ ball x r ∩ range I := by
    have hh := ((convex_ball x r).inter I.convex_range)
      (show A t ∈ _ from ⟨h₁',ht'.1⟩) (show B t ∈ _ from ⟨h₂',ht'.2⟩)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have h : (1-s) • A t + s • B t = l s := by
      unfold l
      rw [sub_smul,one_smul,smul_sub]; abel
    rwa [h] at hh
  have H (s) (hs : s ∈ Icc (0:ℝ) 1) := hm (l s,t⁻¹ • (B t - A t)) (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨(hL s hs).1,h₃'⟩)
  have hd : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hm' : MapsTo l (Icc 0 1) (extChartAt I p).target := fun s hs => (H s hs).2 (hL s hs).2
  have hx : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I p (l s) (deriv l s) (deriv l s) ≤ (t*R)^2 := by
    intro s hs
    have hh : deriv l s = t • (t⁻¹ • (B t - A t)) := by
      rw [smul_inv_smul₀ hp'.ne']
      simpa [l] using (((hasDerivAt_id' s).smul_const (B t - A t)).const_add (A t)).deriv
    have hscale (z : E) : g (l s) (t • z) (t • z) = t^2 * g (l s) z z := by
      rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    rw [hh,← he (hL s (Ioo_subset_Icc_self hs)).2,hscale,mul_pow]
    exact mul_le_mul_of_nonneg_left (H s (Ioo_subset_Icc_self hs)).1.le (sq_nonneg _)
  simpa [l] using travel_bound (mul_pos hp' hR).le hd.contDiffOn hm' hx

end BoundaryArea.LC
