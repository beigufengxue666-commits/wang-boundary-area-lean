import BoundaryArea.NormalData
import BoundaryArea.InwardLength
import BoundaryArea.InwardColumns

/-! 同一条短射线上的端点图、角向矩阵、拉回度量和实际距离控制。 -/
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



abbrev Chart (θ : Space 4) :=
  NormalData d.G (base p) (vector (p:=p) w) d.e θ

theorem chart {θ : Space 4} (ht : ‖θ‖ = 1) : Nonempty (d.Chart θ) := by
  have h : Module.finrank ℝ (Space 4) = 3+1 := by simp [Space]
  obtain ⟨u,ho⟩ := complete_direction ht h
  exact normal_data d.launched.metric h h ho d.launched.ortho

variable [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
    (fun y : M => TangentSpace (𝓡∂ 4) y)]
    [IsRiemannianManifold (𝓡∂ 4) M]

theorem section_data {θ : Space 4} (a : d.Chart θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ c : Columns (𝓡∂ 4) d.path L,
      c.K = d.K ∧ EqOn c.J d.J (Icc 0 L) ∧ EqOn c.V d.V (Icc 0 L) ∧
      (∀ s ∈ Ioc 0 L, 0 < (c.J s).det) ∧
      (∀ s ∈ Icc 0 L, a.endpoint (s • θ) = extChartAt (𝓡∂ 4) (p:M) (d.path s)) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (d.path s) (d.path t) ≤ |s-t|) ∧
      ∀ s ∈ Icc 0 L, ∀ b b' : Space 4, a.metric (s • θ) b b' = inner ℝ b b' +
        ((c.variation.A s *ᵥ projected a.u b) ⬝ᵥ (c.variation.A s *ᵥ projected a.u b') -
          projected a.u b ⬝ᵥ projected a.u b') := by
  have hr := d.launched.regular.mono fun _ h => And.intro (h.1.of_le
    (show (1:WithTop ℕ∞) ≤ 3 by norm_num)) h.2
  have hd : Module.finrank ℝ (Space 4) = 3+1 := by simp [Space]
  obtain ⟨r,hr',h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((a.ray hr).and (d.target.and (a.formula d.launched hd hd)))
  obtain ⟨δ,hδ,hc⟩ := d.columns
  obtain ⟨τ,hτ,hb⟩ := d.distance
  refine ⟨min (min δ τ) (r/2),lt_min (lt_min hδ hτ) (half_pos hr'),?_⟩
  intro L hL
  have h₁ := hL.2.trans (min_le_left _ _)
  have h₂ := hL.2.trans (min_le_right _ _)
  obtain ⟨c,hk,hj,hv,hp,_⟩ := hc L ⟨hL.1,h₁.trans (min_le_left _ _)⟩
  have hm (s) (hs : s ∈ Icc 0 L) : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans h₂) (half_lt_self hr')
  have hw : Icc 0 L ⊆ Icc 0 τ := Icc_subset_Icc_right (h₁.trans (min_le_right _ _))
  refine ⟨c,hk,hj,hv,hp,?_,fun s hs t ht => hb s (hw hs) t (hw ht),?_⟩
  · intro s hs
    have hh := h s (hm s hs)
    exact hh.1.trans ((extChartAt (𝓡∂ 4) (p:M)).right_inv (hh.2.1 hs.1)).symm
  · intro s hs b b'
    rcases hs.1.eq_or_lt with he|he
    · rw [← he,zero_smul,a.initial_metric,c.variation.initial,one_mulVec,one_mulVec,
        sub_self,add_zero]
    · exact (h s (hm s hs)).2.2 he _ ((hj hs).symm.trans (c.variation.jac s)) _ _

end InwardFlow
end BoundaryArea.LC
