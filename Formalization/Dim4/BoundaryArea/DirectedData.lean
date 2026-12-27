import BoundaryArea.DirectedLaunch
import BoundaryArea.DiskBall

/-! 在固定指数图的射线上构造原证明的 Columns，并在同一闭区间上识别拉回度量。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]


variable {p : (𝓡∂ 4).boundary M} {G : Space 4 → Form (Space 4)}
    [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
      (fun y : M => TangentSpace (𝓡∂ 4) y)]
    (d : NormalDisk G (InwardFlow.base p)) (L : Space 4 ≃L[ℝ] Space 4)


variable [IsRiemannianManifold (𝓡∂ 4) M]

theorem directed_data
    (he : EqOn G (metricIn (𝓡∂ 4) (p:M)) (range (𝓡∂ 4)))
    (hg : ContDiffAt ℝ 4 G (InwardFlow.base p))
    (hL : ∀ a b, G (InwardFlow.base p) (L a) (L b) = inner ℝ a b)
    {θ : Space 4} (hu : ‖θ‖ = 1) (hv : 0 < height4.h (L θ)) :

    ∃ ε : ℝ, 0 < ε ∧ ∀ l ∈ Ioc 0 ε,
      ∃ (b : Columns (𝓡∂ 4) (fun t => (extChartAt (𝓡∂ 4) (p:M)).symm (d.map L (t • θ))) l)
        (u : Fin 3 → Space 4),
        (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
        (∀ t ∈ Icc 0 l, d.map L (t • θ) ∈ range (𝓡∂ 4)) ∧
        ∀ s ∈ Icc 0 l, ∀ y z, pulledMetric G (d.map L) (s • θ) y z = inner ℝ y z +
          ((b.variation.A s *ᵥ projected u y) ⬝ᵥ (b.variation.A s *ᵥ projected u z) -
            projected u y ⬝ᵥ projected u z) := by
  obtain ⟨w,f,a,ha,hm⟩ := directed_launch d L he hg hL hu hv
  have hr := f.launched.regular.mono fun _ h => And.intro (h.1.of_le
    (show (1:WithTop ℕ∞) ≤ 3 by norm_num)) h.2
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff_ball.mp (a.ray hr)
  obtain ⟨δ,hδ,hs⟩ := f.section_data a
  refine ⟨min δ (r/2),lt_min hδ (half_pos hr'),?_⟩
  intro l hl
  obtain ⟨c,_,_,_,hp,hx,_,hG⟩ := hs l ⟨hl.1,hl.2.trans (min_le_left _ _)⟩
  let γ := fun t : ℝ => (extChartAt (𝓡∂ 4) (p:M)).symm (d.map L (t • θ))
  have heq : EqOn γ f.path (Icc 0 l) := by
    intro t ht
    have hb : t ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (hl.2.trans (min_le_right _ _))) (half_lt_self hr')
    unfold γ
    rw [← ha,hh t hb]
    rfl
  let b : Columns (𝓡∂ 4) γ l :=
    ⟨c.length,c.J,c.V,c.W,c.Z,c.K,c.dJ,c.dV,c.dW,c.cZ,c.cK,c.zero,c.speed,
      fun t ht => by rw [heq (Ioo_subset_Icc_self ht)]; exact c.inside t ht,
      fun t ht => by rw [heq (Ioo_subset_Icc_self ht)]; exact c.family t ht⟩
  refine ⟨b,a.u,hp,?_,?_⟩
  · intro t ht
    rw [← ha,hx t ht]
    exact mem_range_self _
  · intro s ht y z
    rw [← hm]
    exact hG s ht y z

end BoundaryArea.LC
