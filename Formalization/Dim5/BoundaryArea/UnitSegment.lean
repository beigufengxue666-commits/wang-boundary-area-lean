import BoundaryArea.Before

/-! 任意两异点之间的单位速最短路。这里的速度条件仅用度量定义。 -/
noncomputable section
open Set Filter Topology Manifold Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.Intrinsic
variable {M : Type*} [MetricSpace M] {L t r : ℝ} {γ : ℝ → M}

def UnitSegment (γ : ℝ → M) (L : ℝ) : Prop :=
  ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s-t|

namespace UnitSegment
theorem cont (h : UnitSegment γ L) : ContinuousOn γ (Icc 0 L) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun t ht he => ?_⟩
  rwa [h t ht s hs,← Real.dist_eq]

theorem forwards (h : UnitSegment γ L) (ht : 0 ≤ t) (hr : t+r ≤ L) :
    UnitSegment (fun s => γ (t+s)) r := by
  have hm (s) (hs : s ∈ Icc 0 r) : t+s ∈ Icc 0 L :=
    ⟨add_nonneg ht hs.1,(add_le_add_left hs.2 _).trans hr⟩
  intro s hs u hu
  rw [h _ (hm s hs) _ (hm u hu),add_sub_add_left_eq_sub]

theorem backwards (h : UnitSegment γ L) (ht : t ≤ L) (hr : r ≤ t) :
    UnitSegment (fun s => γ (t-s)) r := by
  have hm (s) (hs : s ∈ Icc 0 r) : t-s ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (hs.2.trans hr),(sub_le_self _ hs.1).trans ht⟩
  intro s hs u hu
  rw [h _ (hm s hs) _ (hm u hu),sub_sub_sub_cancel_left,abs_sub_comm]

end UnitSegment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] [CompactSpace M]

theorem unit_segment (h : ShortCharts (I.interior M)) {p q : M} (hp : p ≠ q) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ (dist p q) = q ∧ UnitSegment γ (dist p q) ∧
      MapsTo γ (Ioo 0 (dist p q)) (I.interior M) := by
  obtain ⟨f,h₀,h₁,hc,_,hd⟩ := minimizing I p (mem_univ _) q (mem_univ _)
  have hl := dist_pos.mpr hp
  have ht (s) (hs : s ∈ Icc 0 (dist p q)) : s / dist p q ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hl.le,(div_le_one hl).mpr hs.2⟩
  refine ⟨fun s => f (s / dist p q),by simpa using h₀,by simpa only [div_self hl.ne'] using h₁,?_,?_⟩
  · intro s hs t ht'
    rw [hd _ (ht s hs) _ (ht t ht'),← sub_div,abs_div,abs_of_pos hl,div_mul_cancel₀ _ hl.ne']
  · intro t ht'
    exact h.before hl hc hd ⟨div_pos ht'.1 hl,(div_lt_one hl).mpr ht'.2⟩

end BoundaryArea.Intrinsic
