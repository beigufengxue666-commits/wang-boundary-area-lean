import BoundaryArea.Cut
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# 多条最短线的排除
相空间路径从终点反向参数化。只要相遇处存在共同局部坐标，
能在坐标中应用常微分方程的局部唯一性，就能沿整个闭区间传播。
-/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace BoundaryArea.Cut
variable {P : Type*} [TopologicalSpace P] [T2Space P]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- 离开单张图后可换图。路径的坐标表示可在端点处延拓。 -/
def CommonODE (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (p q : ℝ → P) (a : ℝ) : Prop :=
  ∃ (i : P → B) (D : Set P) (f g : ℝ → B) (v : ℝ → B → B) (s : ℝ → Set B) (K : ℝ≥0),
    InjOn i D ∧
    (∀ᶠ t in 𝓝[Icc (0:ℝ) 1] a, p t ∈ D ∧ q t ∈ D ∧ f t = i (p t) ∧ g t = i (q t)) ∧
    (∀ᶠ t in 𝓝 a, LipschitzOnWith K (v t) (s t)) ∧
    (∀ᶠ t in 𝓝 a, HasDerivAt f (v t (f t)) t ∧ f t ∈ s t) ∧
    (∀ᶠ t in 𝓝 a, HasDerivAt g (v t (g t)) t ∧ g t ∈ s t)

omit [TopologicalSpace P] [T2Space P] in
theorem CommonODE.agree {p q : ℝ → P} {a : ℝ} (h : CommonODE B p q a)
    (ha : a ∈ Icc (0:ℝ) 1) (he : p a = q a) : p =ᶠ[𝓝[Icc (0:ℝ) 1] a] q := by
  obtain ⟨i,D,f,g,v,s,K,hi,hD,hv,hf,hg⟩ := h
  obtain ⟨_,_,h₁,h₂⟩ := hD.self_of_nhdsWithin ha
  have heq : f a = g a := by rw [h₁,h₂,he]
  have hh := ODE_solution_unique_of_eventually hv hf hg heq
  filter_upwards [hD,hh.filter_mono nhdsWithin_le_nhds] with t ht he'
  exact hi ht.1 ht.2.1 (ht.2.2.1.symm.trans (he'.trans ht.2.2.2))

theorem propagate {p q : ℝ → P} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) (he : p 0 = q 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, p t = q t → CommonODE B p q t) : p 1 = q 1 := by
  let A := {t | p t = q t}
  have hc : IsClosed (A ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hp hq
  refine hc.mem_of_ge_of_forall_exists_gt he zero_le_one ?_
  intro t ht
  have hm := Ico_subset_Icc_self ht.2
  have hn : 𝓝[>] t ≤ 𝓝[Icc (0:ℝ) 1] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT ht.2.2)
      (fun _ hv => ⟨ht.2.1.trans hv.1.le,hv.2⟩)))
  obtain ⟨u,hu,he'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.2.2)).and
    (((h t hm ht.1).agree hm ht.1).filter_mono hn)).exists
  exact ⟨u,he',hu⟩

variable {T V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem label_injective {R : Set T} (v : T → V) (b : T → ℝ) (J : E → V)
    (A : T → E →L[ℝ] ℝ) (p : T → ℝ → P)
    (hj : Function.Surjective J)
    (hv : ∀ u ∈ R, ‖v u‖^2 + (b u)^2 = 1 ∧ 0 < b u)
    (ha : ∀ u ∈ R, ∀ w, A u w = inner ℝ (v u) (J w))
    (h₀ : ∀ u ∈ R, ∀ w ∈ R, v u = v w → b u = b w → p u 0 = p w 0)
    (hc : ∀ u ∈ R, ContinuousOn (p u) (Icc 0 1))
    (ho : ∀ u ∈ R, ∀ w ∈ R, ∀ t ∈ Icc (0:ℝ) 1,
      p u t = p w t → CommonODE B (p u) (p w) t)
    (h₁ : InjOn (fun u => p u 1) R) : InjOn A R := by
  intro u hu w hw he
  have hvel : v u = v w := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨y,rfl⟩ := hj z
    rw [← ha u hu,← ha w hw,he]
  have hb : b u = b w := by
    obtain ⟨h₁',hp⟩ := hv u hu
    obtain ⟨h₂',hq⟩ := hv w hw
    rw [hvel] at h₁'
    nlinarith
  exact h₁ hu hw (propagate (hc u hu) (hc w hw) (h₀ u hu w hw hvel hb) (ho u hu w hw))

end BoundaryArea.Cut
