import BoundaryArea.Energy
import BoundaryArea.Action
import BoundaryArea.NoConjugate
import BoundaryArea.IndexSum

/-! # 由带折点的曲线变分排除内部共轭
变分使用流形内的曲线。只需对能量密度做逐点微分，积分极小性和二阶变分积分由此推出。 -/
noncomputable section
open Set Filter MeasureTheory Manifold Bundle Topology Matrix
open scoped Manifold
namespace BoundaryArea.Intrinsic
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    {m : ℕ} {s L : ℝ} {p z : M}

/-- 左右两片沿参数 x 变动，允许在 s 处转折。两个外端点固定。 -/
def Admissible (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (p z : M) (s L : ℝ) (d e : Radial.Density) : Prop :=
  (∀ t ∈ Ioo 0 s, d.value 0 t = 1) ∧ (∀ t ∈ Ioo s L, e.value 0 t = 1) ∧
  ∀ᶠ x in 𝓝 (0:ℝ), ∃ g h : ℝ → M, g 0 = p ∧ g s = h s ∧ h L = z ∧
    Represents I 0 s g (d.value x) ∧ Represents I s L h (e.value x)

theorem Admissible.minimum {d e : Radial.Density} (h : Admissible I p z s L d e)
    (hs : s ∈ Ioo 0 L) (hl : L = dist p z) :
    IsLocalMin (fun x => d.energy 0 s x + e.energy s L x) 0 := by
  refine Filter.Eventually.mono h.2.2 ?_
  rintro x ⟨g,k,hg,hk,hz,h₁,h₂⟩
  change d.energy 0 s 0 + e.energy s L 0 ≤ d.energy 0 s x + e.energy s L x
  rw [d.at_unit hs.1.le h.1,e.at_unit hs.2.le h.2.1,sub_zero,show s+(L-s)=L by ring]
  have ha := action_bound hs.1.le (d.c₀ x) h₁
  have hb := action_bound hs.2.le (e.c₀ x) h₂
  rw [hg,hk] at ha
  rw [hz] at hb
  conv_lhs => rw [hl]
  exact (dist_triangle p (k s) z).trans (add_le_add ha hb)

def Bending (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (p z : M) (v : Variation m L) : Prop :=
  ∀ s ∈ Ioo 0 L, ∀ X Y : Radial.Field m, X.y 0 = 0 → X.y s = 0 → Y.y 0 = 0 → Y.y L = 0 →
    ∀ q : ℝ, ∃ d e : Radial.Density, Admissible I p z s L d e ∧
      (∀ t ∈ Icc 0 s, d.second 0 t = v.squareTerm t (X.y t + q • Y.y t) (X.dy t + q • Y.dy t)) ∧
      (∀ t ∈ Icc s L, e.second 0 t = v.squareTerm t (q • Y.y t) (q • Y.dy t))

theorem Bending.second {v : Variation m L} (h : Bending I p z v) (hl : L = dist p z) :
    v.SecondVariation := by
  intro s hs X Y h₀ h₁ h₂ h₃ q
  obtain ⟨d,e,had,hd,he⟩ := h s hs X Y h₀ h₁ h₂ h₃ q
  rw [← v.expansion hs X Y q hd he]
  exact d.second_minimum e hs.1.le hs.2.le (had.minimum hs hl)

end BoundaryArea.Intrinsic
