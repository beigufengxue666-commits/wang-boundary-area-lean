import BoundaryArea.Components
import BoundaryArea.MetricInterior

/-! 对实际能量密度，只在每一光滑片的内点用坐标变分计算，端点由连续性补齐。
单一时刻的辅助变分只需保持该时刻的速度平方函数。 -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open Matrix Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.Four
open Intrinsic Radial LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {t L : ℝ} {r : ℝ → M} {v : Variation 3 L} {d : Density}

def TestAt (I : ModelWithCorners ℝ (Space 4) H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (r : ℝ → M) (v : Variation 3 L) (d : Density) (t : ℝ) (y z : Coeff 3) : Prop :=
  let p := r t
  let g := metricIn I p
  ∃ (c : ℝ × ℝ → Space 4) (e : Fin 3 → Space 4),
    c (0,t) = extChartAt I p p ∧ ContDiffAt ℝ 3 c (0,t) ∧
    (∀ᶠ a in 𝓝 (0:ℝ), d.value a t = (1 + velocitySquare g c (a,t))/2) ∧
    (∀ᶠ s in 𝓝 t, nabla g c varDir (partialD varDir c) (0,s) = 0) ∧
    Ortho (g (c (0,t))) e ∧
    partialD varDir c (0,t) = assemble e y ∧
    nabla g c timeDir (partialD varDir c) (0,t) = assemble e z ∧
    v.K t = sectionMatrix g (c (0,t)) (partialD timeDir c (0,t)) e

def Tests (I : ModelWithCorners ℝ (Space 4) H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (r : ℝ → M) (p x : M) (v : Variation 3 L) : Prop :=
  ∀ s ∈ Ioo 0 L, ∀ X Y : Radial.Field 3, X.y 0 = 0 → X.y s = 0 → Y.y 0 = 0 → Y.y L = 0 →
    ∀ q : ℝ, ∃ d e : Density, Admissible I p x s L d e ∧
      (∀ t ∈ Ioo 0 s, TestAt I r v d t (X.y t + q • Y.y t) (X.dy t + q • Y.dy t)) ∧
      (∀ t ∈ Ioo s L, TestAt I r v e t (q • Y.y t) (q • Y.dy t))

variable [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]

theorem TestAt.value {y z : Coeff 3} (h : TestAt I r v d t y z) (hi : r t ∈ I.interior M) :
    d.second 0 t = v.squareTerm t y z := by
  obtain ⟨c,e,h₀,hc,hv,hz,he,hy,hd,hk⟩ := h
  have hg : MetricAt (metricIn I (r t)) (c (0,t)) := by rw [h₀]; exact interiorMetric I hi
  exact square_second d v e y z hg hc hv hz he hy hd hk

theorem tests_closed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hi : ∀ s ∈ Ioo 0 L, r s ∈ I.interior M)
    {y z : ℝ → Coeff 3} (hy : Continuous y) (hz : Continuous z)
    (ht : ∀ s ∈ Ioo a b, TestAt I r v d s (y s) (z s)) :
    ∀ s ∈ Icc a b, d.second 0 s = v.squareTerm s (y s) (z s) := by
  have hc : ContinuousOn (fun s => v.squareTerm s (y s) (z s)) (Icc 0 L) := by
    apply (dot_cont hz hz).continuousOn.sub
    have hk : ContinuousOn (fun s => v.K s *ᵥ y s) (Icc 0 L) := by
      apply continuousOn_pi.mpr
      intro i
      change ContinuousOn (fun s => ∑ j, v.K s i j * y s j) _
      exact continuousOn_finset_sum Finset.univ fun j _ =>
        (v.cK i j).mul ((continuous_apply j).comp hy).continuousOn
    simp only [dotProduct]
    exact continuousOn_finset_sum Finset.univ fun j _ =>
      ((continuousOn_pi.mp hk) j).mul ((continuous_apply j).comp hy).continuousOn
  have hd : Continuous (d.second 0) := d.c₂.comp (continuous_const.prodMk continuous_id)
  intro s hs
  have hx : s ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hs
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique_of_eventuallyEq
    (hd.continuousWithinAt (s:=Ioo a b) (x:=s))
    (((hc.mono (Icc_subset_Icc ha hb)) s hs).mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (ht u hu).value (hi _ (Ioo_subset_Ioo ha hb hu))

theorem Tests.bending {p x : M} (h : Tests I r p x v)
    (hi : ∀ s ∈ Ioo 0 L, r s ∈ I.interior M) : Bending I p x v := by
  intro s hs X Y h₀ h₁ h₂ h₃ q
  obtain ⟨d,e,had,hd,he⟩ := h s hs X Y h₀ h₁ h₂ h₃ q
  have hx : Continuous X.y := continuous_iff_continuousAt.mpr fun t => (X.diff t).continuousAt
  have hy : Continuous Y.y := continuous_iff_continuousAt.mpr fun t => (Y.diff t).continuousAt
  have hy₁ : Continuous (fun s => q • Y.y s) := continuous_const.smul hy
  have hy₂ : Continuous (fun s => q • Y.dy s) := continuous_const.smul Y.cont
  exact ⟨d,e,had,tests_closed le_rfl hs.1 hs.2.le hi (hx.add hy₁) (X.cont.add hy₂) hd,
    tests_closed hs.1.le hs.2 le_rfl hi hy₁ hy₂ he⟩

end BoundaryArea.Four
