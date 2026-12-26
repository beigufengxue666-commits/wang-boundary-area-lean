import BoundaryArea.BoundaryTensor

/-! # 第二基本形式下界给出边界屏障
D 与 H 分别是内正定义函数的方向导数与协变 Hessian。
中心处只对切向量使用 H = -C。以单位球紧性得到邻域中的严格不等式。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Submodule
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
variable {T : Tensor I M} {p : I.boundary M}

structure Defining (T : Tensor I M) (p : I.boundary M) where
  D : Space 4 → Space 4 → ℝ
  Hρ : Space 4 → Space 4 → ℝ
  frame : Space 4 ≃ₗᵢ[ℝ] TangentSpace I (p:M)
  dCont : Continuous (fun z : Space 4 × Space 4 => D z.1 z.2)
  hCont : Continuous (fun z : Space 4 × Space 4 => Hρ z.1 z.2)
  normal : ∀ v, D 0 v = -inner ℝ (frame v) (T.ν p)
  shape : ∀ v, ∀ hv : frame v ∈ PlaneAt p (T.ν p),
    Hρ 0 v = -T.C p ⟨frame v,hv⟩ ⟨frame v,hv⟩

namespace Defining
variable (b : Defining T p)

theorem uniform (hc : T.lower 1) :
    ∃ U ∈ 𝓝 (0:Space 4), ∀ z ∈ U, ∀ v : Space 4, ‖v‖ = 1 →
      b.D z v = 0 → b.Hρ z v < 0 := by
  let N := {y : Space 4 × Space 4 | b.D y.1 y.2 ≠ 0} ∪
    {y : Space 4 × Space 4 | b.Hρ y.1 y.2 < 0}
  have ho : IsOpen N := (isOpen_ne_fun b.dCont continuous_const).union
    (isOpen_lt b.hCont continuous_const)
  have hs : {(0:Space 4)} ×ˢ sphere (0:Space 4) 1 ⊆ N := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    change z = 0 at hz
    subst z
    rw [mem_sphere,dist_zero_right] at hv
    by_cases hd : b.D 0 v = 0
    · have he : b.frame v ∈ PlaneAt p (T.ν p) := by
        rw [b.normal,neg_eq_zero] at hd
        exact mem_orthogonal_singleton_iff_inner_left.mpr hd
      right
      change b.Hρ 0 v < 0
      rw [b.shape v he,neg_lt_zero]
      apply lt_of_lt_of_le _ (hc p _)
      change 0 < 1*‖b.frame v‖^2
      rw [b.frame.norm_map,hv]
      norm_num
    · exact Or.inl hd
  obtain ⟨U,V,hu,_,h₁,h₂,hh⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hs
  refine ⟨U,hu.mem_nhds (h₁ (mem_singleton _)),?_⟩
  intro z hz v hv hd
  have h := hh (show (z,v) ∈ U ×ˢ V from ⟨hz,h₂ (by rwa [mem_sphere,dist_zero_right])⟩)
  exact (show b.D z v ≠ 0 ∨ b.Hρ z v < 0 from h).resolve_left (fun hn => hn hd)

def Along (U : Set (Space 4)) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ 0 ≤ f 0 ∧ 0 ≤ f 1 ∧
  ∀ s ∈ Ioo (0:ℝ) 1, ∃ z ∈ U, ∃ v : Space 4, ‖v‖ = 1 ∧ ∃ L > 0,
    (∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t) ∧
    HasDerivAt f (L*b.D z v) s ∧ HasDerivAt (deriv f) (L^2*b.Hρ z v) s

def Extension : Prop :=
  ∀ U ∈ 𝓝 (0:Space 4), ∃ V ∈ 𝓝 (p:M), ∃ δ : M → M → ℝ,
    (∀ a ∈ V, ∀ x ∈ V, δ a x ≤ dist a x) ∧
    ∀ a ∈ V, ∀ x ∈ V, a ≠ x → ∃ f : ℝ → ℝ, b.Along U f ∧
      ((∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) → dist a x ≤ δ a x) ∧
      (a ≠ p → x ≠ p → δ a p + δ p x ≤ δ a x → ∃ t ∈ Ioo (0:ℝ) 1, f t = 0)

end Defining

theorem short_of_extension (hc : T.lower 1)
    (he : ∀ p, ∃ b : Defining T p, b.Extension) : ShortCharts (I.interior M) := by
  intro p hp
  have hp' : p ∈ I.boundary M := by rwa [← ModelWithCorners.compl_interior]
  obtain ⟨b,hb⟩ := he ⟨p,hp'⟩
  obtain ⟨U,hU,hneg⟩ := b.uniform hc
  obtain ⟨V,hV,δ,hd,hg⟩ := hb U hU
  refine ⟨V,hV,δ,hd,?_⟩
  intro a ha x hx hax
  obtain ⟨f,hf,hl,ht⟩ := hg a ha x hx hax
  refine ⟨f,⟨hf.1,hf.2.1,hf.2.2.1,?_⟩,hl,ht⟩
  intro s hs _ h₀
  obtain ⟨z,hz,v,hv,L,hL,hf',h₁,h₂⟩ := hf.2.2.2 s hs
  rw [h₁.deriv] at h₀
  have hn := hneg z hz v hv ((mul_eq_zero.mp h₀).resolve_left hL.ne')
  exact ⟨hf',_,mul_neg_of_pos_of_neg (pow_pos hL 2) hn,h₂⟩

end BoundaryArea.Four
