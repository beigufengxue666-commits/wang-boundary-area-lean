import BoundaryArea.LocalBounds
import BoundaryArea.MetricSplit
import Mathlib.Analysis.Calculus.MeanValue

/-! 在最后一小段上使用导数的上界，不假设长距离函数可微。 -/
noncomputable section
open Set Filter Metric MeasureTheory Topology
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → ℝ} {x z v : E} {K r : ℝ}

theorem short_taylor (hd : ∀ y ∈ ball x r, DifferentiableAt ℝ g y ∧
    DifferentiableAt ℝ (fderiv ℝ g) y ∧ ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ K)
    (hk : 0 ≤ K) (hz : z ∈ ball x (r/2)) (hv : ‖v‖ < r/2) :
    g (z+v) ≤ g z + fderiv ℝ g z v + K*‖v‖^2 := by
  have hsub : closedBall z ‖v‖ ⊆ ball x r := by
    intro y hy
    exact mem_ball.mpr (by linarith only [dist_triangle y z x,mem_closedBall.mp hy,mem_ball.mp hz,hv])
  have h₀ : z ∈ closedBall z ‖v‖ := mem_closedBall_self (norm_nonneg _)
  have h₁ : z+v ∈ closedBall z ‖v‖ := by
    simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,le_refl]
  have h := convex_closedBall z ‖v‖
  have he (y : E) (hy : y ∈ closedBall z ‖v‖) :
      ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K*‖v‖ := by
    have t := h.norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (hd a (hsub ha)).2.1) (fun a ha => (hd a (hsub ha)).2.2) h₀ hy
    exact t.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using mem_closedBall.mp hy) hk)
  have ht := h.norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hd y (hsub hy)).1) he h₀ h₁
  rw [add_sub_cancel_left,Real.norm_eq_abs] at ht
  linarith only [(le_abs_self _).trans ht]

variable {M : Type*} [MetricSpace M] {p : M} {j : E → M} {δ : ℝ}

def LastPoint (p : M) (j : E → M) (δ : ℝ) (y : M) (z : E) : Prop :=
  dist p y + dist y (j z) = dist p (j z) ∧ dist y (j z) = δ

def remaining (j : E → M) (y : M) (v : E) := dist y (j v)

/-- 在每一条可能的末段上，末段距离光滑，中心斜率严格小于一。
仅在末段的起点及终点附近使用二阶导数的连续性。 -/
def LastRegular (p : M) (j : E → M) (δ : ℝ) (x : E) : Prop :=
  ∀ y : M, LastPoint p j δ y x →
    ‖fderiv ℝ (remaining j y) x‖ < 1 ∧
    ContinuousAt (fun q : M × E => fderiv ℝ (remaining j q.1) q.2) (y,x) ∧
    ContinuousAt (fun q : M × E => ‖fderiv ℝ (fderiv ℝ (remaining j q.1)) q.2‖) (y,x) ∧
    ∀ᶠ q : M × E in 𝓝 (y,x), DifferentiableAt ℝ (remaining j q.1) q.2 ∧
      DifferentiableAt ℝ (fderiv ℝ (remaining j q.1)) q.2

def BoundOn (p : M) (j : E → M) (δ : ℝ) (x : E) (U : Set M) : Prop :=
  ∃ r > 0, ∃ K ≥ 0, ∃ A < 1, ∀ y ∈ U, ∀ z ∈ ball x r, LastPoint p j δ y z →
    ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ A ∧ ∀ v : E, ‖v‖ < r →
      dist p (j (z+v)) ≤ dist p (j z) + L v + (K/2)*‖v‖^2

theorem at_last (hj : Continuous j) (h : LastRegular p j δ x) (y : M) :
    ∃ U ∈ 𝓝 y, BoundOn p j δ x U := by
  by_cases hy : LastPoint p j δ y x
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := h y hy
    obtain ⟨A,ha,ha'⟩ := exists_between h₀
    let K := ‖fderiv ℝ (fderiv ℝ (remaining j y)) x‖ + 1
    have hk : 0 ≤ K := by unfold K; positivity
    have hk' : ‖fderiv ℝ (fderiv ℝ (remaining j y)) x‖ < K := lt_add_one _
    have ha₁ : ∀ᶠ q : M × E in 𝓝 (y,x), ‖fderiv ℝ (remaining j q.1) q.2‖ < A :=
      h₁.norm.tendsto.eventually (gt_mem_nhds ha)
    have ha₂ : ∀ᶠ q : M × E in 𝓝 (y,x), ‖fderiv ℝ (fderiv ℝ (remaining j q.1)) q.2‖ < K :=
      h₂.tendsto.eventually (gt_mem_nhds hk')
    have hh := ha₁.and (ha₂.and h₃)
    rw [nhds_prod_eq] at hh
    obtain ⟨U,hU,V,hV,hs⟩ := Filter.mem_prod_iff.mp hh
    obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨U,hU,r/2,half_pos hr,2*K,by positivity,A,ha',?_⟩
    intro w hw z hz he
    have ht (a : E) (ha : a ∈ ball x r) := hs (show (w,a) ∈ U ×ˢ V from ⟨hw,hV' ha⟩)
    refine ⟨fderiv ℝ (remaining j w) z,
      (ht z (ball_subset_ball (half_le_self hr.le) hz)).1.le,?_⟩
    intro v hv
    have he' := short_taylor (g:=remaining j w) (fun a ha =>
      ⟨(ht a ha).2.2.1,(ht a ha).2.2.2,(ht a ha).2.1.le⟩) hk hz hv
    change dist w (j (z+v)) ≤ dist w (j z) + fderiv ℝ (remaining j w) z v + K*‖v‖^2 at he'
    linarith only [he',he.1,dist_triangle p w (j (z+v))]
  · have hc : IsClosed {q : M × E | LastPoint p j δ q.1 q.2} :=
      (isClosed_eq ((continuous_const.dist continuous_fst).add
        (continuous_fst.dist (hj.comp continuous_snd)))
        (continuous_const.dist (hj.comp continuous_snd))).inter
        (isClosed_eq (continuous_fst.dist (hj.comp continuous_snd)) continuous_const)
    have hn := hc.isOpen_compl.mem_nhds (show (y,x) ∈ {q : M × E | LastPoint p j δ q.1 q.2}ᶜ from hy)
    rw [nhds_prod_eq] at hn
    obtain ⟨U,hU,V,hV,hs⟩ := Filter.mem_prod_iff.mp hn
    obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨U,hU,r,hr,0,le_rfl,0,zero_lt_one,?_⟩
    intro w hw z hz he
    exact False.elim (hs (show (w,z) ∈ U ×ˢ V from ⟨hw,hV' hz⟩) he)

end BoundaryArea.Weak
