import BoundaryArea.DiskStay
import BoundaryArea.MetricExtension

/-! 原稿的第二基本形式条件给出边界图中严格的切向凸性。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 2 (Space 4) (fun y : M => TangentSpace I4 y)]


theorem height_bent (hc : (height4.boundaryForm M).lower 1) (p : (I4).boundary M)
    {g : Space 4 → Form (Space 4)}
    (he : EqOn g (metricIn I4 (p:M)) (range I4))
    (hg : MetricAt g (extChartAt I4 (p:M) (p:M))) :
    Bent g height4.h (extChartAt I4 (p:M) (p:M)) := by
  intro v hv ht
  let w := (coframe I4 (p:M)).symm v
  have heq : coframe I4 (p:M) w = v := (coframe I4 (p:M)).apply_symm_apply v
  let u : PlaneAt p (height4.normal (p:M)) :=
    ⟨w,(height4.tangent_iff p w).mpr (by rw [heq,ht])⟩
  have hu : u ≠ 0 := by
    intro h₀
    have hz : w = 0 := congrArg Subtype.val h₀
    apply hv
    rw [← heq,hz,map_zero]
  have hpos : 0 < height4.shape p u u :=
    lt_of_lt_of_le (mul_pos zero_lt_one (pow_pos (norm_pos_iff.mpr hu) 2)) (hc p u)
  rw [Height.shape_eq,gamma_extension (x:=extChartAt I4 (p:M) (p:M)) he (I4).uniqueDiffOn (mem_range_self _) hg] at hpos
  have hu' : coframe I4 (p:M) u = v := heq
  rw [hu'] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

end BoundaryArea.Four

namespace BoundaryArea.Intrinsic

/-- ShortCharts 所需的严格三角性质也足以反推该接口。若折线路径严格更长，
    可直接用内蕴距离作 δ。此时接口中针对取等的蕴涵前提不成立。 -/
theorem short_iff_strict {X : Type*} [MetricSpace X] {O : Set X} :
    ShortCharts O ↔ ∀ p ∉ O, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      a ≠ b → a ≠ p → b ≠ p → dist a b < dist a p + dist p b := by
  refine ⟨fun h _ hp => h.strict hp,?_⟩
  intro h p hp
  obtain ⟨U,hU,hs⟩ := h p hp
  refine ⟨U,hU,dist,fun _ _ _ _ => le_rfl,?_⟩
  intro a ha b hb hab
  have hc : Barrier (fun _ => 1) :=
    ⟨continuousOn_const,zero_le_one,zero_le_one,fun _ _ h₀ => (not_le.mpr zero_lt_one h₀).elim⟩
  exact ⟨_,hc,fun _ => le_rfl,fun hp' hp'' he => ((hs a ha b hb hab hp' hp'').not_ge he).elim⟩

end BoundaryArea.Intrinsic
