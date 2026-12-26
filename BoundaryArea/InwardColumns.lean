import BoundaryArea.Recenter
import BoundaryArea.InwardCurvature
import BoundaryArea.Columns

/-! 完成原接口 Four.Columns 需要的所有字段。长度为任意充分小的正数。 -/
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

variable [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
    (fun y : M => TangentSpace (𝓡∂ 4) y)]

theorem centered : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    d.path t ∈ (𝓡∂ 4).interior M ∧ ∀ j : Fin 3,
      Column (metricIn (𝓡∂ 4) (d.path t)) (extChartAt (𝓡∂ 4) (d.path t) (d.path t))
        d.J (d.K t) t j := by
  filter_upwards [d.entered,d.fixed_columns,d.regular_metric] with t h hf hg
  intro ht
  have hh := h ht
  exact ⟨hh.2.1,fun j => (hf j).recenter d.agree hg hh.1 hh.2.1⟩

theorem columns : ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ c : Columns (𝓡∂ 4) d.path L,
    c.K = d.K ∧ EqOn c.J d.J (Icc 0 L) ∧ EqOn c.V d.V (Icc 0 L) ∧
    (∀ s ∈ Ioc 0 L, 0 < (c.J s).det) ∧
    (∀ s ∈ Ioc 0 L, follows (𝓡∂ 4) (p:M) d.Φ ((base p,vector (p:=p) w),s)) ∧
    ∀ s ∈ Icc 0 L, (ofMetric (𝓡∂ 4) M).represents (d.path s) (c.K s) := by
  obtain ⟨ε,hε,ha⟩ := d.launched.variation (by simp [Space]) d.smooth
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp (d.centered.and (d.entered.and d.represents))
  refine ⟨min ε (r/2),lt_min hε (half_pos hr),?_⟩
  intro L hL
  have hb (s) (hs : s ∈ Icc 0 L) : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans (hL.2.trans (min_le_right _ _))) (half_lt_self hr)
  obtain ⟨v,hk,hj,hv,hpos⟩ := ha L ⟨hL.1,hL.2.trans (min_le_left _ _)⟩
  have hinside (s) (hs : s ∈ Ioo 0 L) := (hh s (hb s (Ioo_subset_Icc_self hs))).1 hs.1
  have hp (s) (hs : s ∈ Icc 0 L) : (ofMetric (𝓡∂ 4) M).represents (d.path s) (v.K s) := by
    rw [hk]
    exact (hh s (hb s hs)).2.2 hs.1
  refine ⟨⟨hL.1,v.J,v.V,v.W,v.Z,v.K,v.dJ,v.dV,v.dW,v.cZ,v.cK,v.zero,v.speed,
    fun s hs => (hinside s hs).1,?_⟩,hk,hj,hv,hpos,
    fun s hs => (hh s (hb s (Ioc_subset_Icc_self hs))).2.1 hs.1,hp⟩
  intro s hs j
  have he : v.J =ᶠ[𝓝 s] d.J := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hj (Ioo_subset_Icc_self ht)
  rw [hk]
  exact ((hinside s hs).2 j).congr he

end InwardFlow
end BoundaryArea.LC
