import BoundaryArea.InwardCurvature
import BoundaryArea.ManifoldVelocity
import BoundaryArea.Action

/-! 内向短射线在闭区间上是可容许路径。由真实黎曼距离推出速度控制。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]

namespace InwardFlow
variable {p : (𝓡∂ 4).boundary M} {w : TangentSpace (𝓡∂ 4) (p:M)} (d : InwardFlow p w)


theorem target : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
    d.point t ∈ (extChartAt (𝓡∂ 4) (p:M)).target := by
  filter_upwards [d.entered] with t hh
  intro ht
  rcases ht.eq_or_lt with h|h
  · subst t
    unfold point
    rw [d.launched.origin]
    exact (extChartAt (𝓡∂ 4) (p:M)).map_source (mem_extChartAt_source _)
  exact (hh h).1

theorem unit_speed : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    ‖mfderiv 𝓘(ℝ) (𝓡∂ 4) d.path t 1‖^2 = 1 := by
  have hh : ContDiffAt ℝ 3 d.point 0 := d.launched.track_smooth.1
  filter_upwards [d.entered,d.launched.frame,hh.eventually (by simp),
    eventually_eventually_nhds.mpr d.target] with t ht hf hd he
  intro hp
  have hc : ContinuousAt d.path t := by
    have hm : ∀ᶠ s in 𝓝 t, d.point s ∈ (extChartAt (𝓡∂ 4) (p:M)).target := by
      filter_upwards [he,Ioi_mem_nhds hp] with s hs hs'
      exact hs (le_of_lt hs')
    have hl := (contMDiffOn_extChartAt_symm (n:=3) (I:=𝓡∂ 4) (p:M)).continuousOn
    exact (hl _ (hm.self_of_nhds)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hd.continuousAt,hm⟩)
  have hv := ((ht hp).2.2.velocity hc).2
  change mfderiv 𝓘(ℝ) (𝓡∂ 4) d.path t 1 = liftAt (𝓡∂ 4) (p:M) (d.path t)
    (rate d.Φ (base p) (vector (p:=p) w) t) at hv
  rw [hv,← real_inner_self_eq_norm_sq]
  have hz : d.point t ∈ range (𝓡∂ 4) := by
    have h₀ := (extChartAt (𝓡∂ 4) (p:M)).right_inv (show d.point t ∈ _ from (ht hp).1)
    rw [← h₀]; exact mem_range_self _
  have hu := (ortho_launch hf 0).1
  change d.G (d.point t) _ _ = 1 at hu
  rw [d.agree hz] at hu
  exact hu

theorem admissible : ∃ ε : ℝ, 0 < ε ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ ε →
    Represents (𝓡∂ 4) a b d.path (fun _ => 1) := by
  have hh : ContDiffAt ℝ 3 d.point 0 := d.launched.track_smooth.1
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hh.eventually (by simp)).and (d.target.and d.unit_speed))
  refine ⟨r/2,half_pos hr,?_⟩
  intro a b ha _ hb
  have hm (t) (ht : t ∈ Icc a b) : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (ha.trans ht.1)]
    exact lt_of_le_of_lt (ht.2.trans hb) (half_lt_self hr)
  have hd : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Space 4) 1 d.point (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mpr fun t ht =>
      ((h t (hm t ht)).1.of_le (by norm_num)).contDiffWithinAt
  refine ⟨(contMDiffOn_extChartAt_symm (I:=𝓡∂ 4) (p:M)).comp hd
    (fun t ht => (h t (hm t ht)).2.1 (ha.trans ht.1)),?_⟩
  intro t ht
  rw [(h t (hm t (Ioo_subset_Icc_self ht))).2.2 (lt_of_le_of_lt ha ht.1)]
  norm_num

theorem distance [IsRiemannianManifold (𝓡∂ 4) M] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Icc 0 ε, ∀ b ∈ Icc 0 ε, dist (d.path a) (d.path b) ≤ |a-b| := by
  obtain ⟨ε,hε,h⟩ := d.admissible
  have h₀ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ε) :
      dist (d.path a) (d.path b) ≤ b-a := by
    simpa using action_bound hab continuous_const (h a b ha hab hb)
  refine ⟨ε,hε,?_⟩
  intro a ha b hb
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀ a b ha.1 h hb.2
  · rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀ b a hb.1 h ha.2

end InwardFlow
end BoundaryArea.LC
