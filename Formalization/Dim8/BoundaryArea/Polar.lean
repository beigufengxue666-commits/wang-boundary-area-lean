import BoundaryArea.Shortest

/-! 从随极点变化的径向映射与拉回度量构造 Fan。
图表示只在最短向量上与原映射一致，允许跨边界延拓。 -/
noncomputable section
open Set Filter Metric Topology Manifold Bundle
open scoped Manifold
namespace BoundaryArea.Intrinsic
open Rigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Polar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : I.boundary M) extends Flow E (p:M) where
  G : E → E → E → ℝ
  smoothMetric : ∀ a b, ContinuousOn (fun z => G z a b) toFlow.D
  originChart : ∃ (g : E → E) (L : E ≃L[ℝ] E) (u : M → E),
    HasStrictFDerivAt g (L : E →L[ℝ] E) 0 ∧ ∀ᶠ z in 𝓝[toFlow.D] (0:E), g z = u (F z)
  radialChart : ∀ z ∈ toFlow.D, (∀ a b, G z a b = inner ℝ a b) →
    F z ∈ I.interior M → ChartDifferential F z

namespace Polar
variable {p : I.boundary M} (f : Polar E p)

def K : Set E := f.toFlow.D ∩ {z | ∀ a b, f.G z a b = inner ℝ a b}

omit [CompleteSpace V] in
theorem closed_K : IsClosed f.K := by
  have he : f.K = ⋂ a : E, ⋂ b : E,
      f.toFlow.D ∩ (fun z => f.G z a b) ⁻¹' {inner ℝ a b} := by
    ext z
    simp only [K,mem_inter_iff,mem_setOf_eq,mem_iInter,mem_preimage,mem_singleton_iff]
    exact ⟨fun h a b => ⟨h.1,h.2 a b⟩,fun h => ⟨(h 0 0).1,fun a b => (h a b).2⟩⟩
  rw [he]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    (f.smoothMetric a b).preimage_isClosed_of_isClosed f.toFlow.closed_D isClosed_singleton

variable [CompleteSpace E] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (h : ShortCharts (I.interior M)) {c : E} (hc : ‖c‖ = 1)

def fan (f : Polar E p) (h : ShortCharts (I.interior M)) (hc : ‖c‖ = 1) : Fan E M where
  p := p
  c := c
  unit := hc
  D := f.toFlow.D
  K := f.K
  O := I.interior M
  F := f.F
  closed := f.toFlow.closed_D
  closedK := f.closed_K
  op := open_inside I M
  dense := dense_inside I M
  paths := inside_segments I h
  cont := f.cont.mono inter_subset_left
  radial := fun _ hz => hz.2
  before := f.toFlow.before h
  pole_boundary := by
    change (p:M) ∈ (I.interior M)ᶜ
    rw [ModelWithCorners.compl_interior]
    exact p.property
  normal := by
    obtain ⟨g,L,u,hd,he⟩ := f.originChart
    exact pole_injective hd he

theorem charts : (f.fan h hc).Charts := by
  apply Fan.charts_of_differential
  intro z hz ho
  exact f.radialChart z hz.1 hz.2.2 ho

end Polar
end BoundaryArea.Intrinsic
