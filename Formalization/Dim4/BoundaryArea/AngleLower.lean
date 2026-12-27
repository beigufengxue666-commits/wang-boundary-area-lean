import BoundaryArea.Collar
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! 定量边界屏障。沿从边界向内的短线段减去一个两端为零的抛物线。
在内点极小时，一阶导数很小而二阶导数严格为负，导致矛盾。 -/
noncomputable section
open Set Metric Manifold Bundle Filter Topology
open scoped Manifold
namespace BoundaryArea.Four
open Intrinsic

def arch (L a t : ℝ) := L*a*t*(1-t)

theorem arch_deriv (L a t : ℝ) : HasDerivAt (arch L a) (L*a*(1-2*t)) t := by
  have h := ((hasDerivAt_id' t).const_mul (L*a)).mul ((hasDerivAt_id' t).const_sub 1)
  convert h using 1
  ring

theorem slope_from_barrier {q : ℝ → ℝ} {d : ℝ} (h : Barrier q) (hz : q 0 = 0)
    (hd : HasDerivAt q d 0) : 0 ≤ d := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have hp : 0 < t := ht
  rw [slope_def_field,hz,sub_zero,sub_zero]
  exact div_nonneg (h.positive ⟨hp,ht'⟩).le hp.le

theorem slope_bound {L a b : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hsmall : a ≤ L/8) (hc : ContinuousOn f (Icc 0 1)) (hf : f 0 = 0) (hg : 0 ≤ f 1)
    (hb : HasDerivAt f (L*b) 0)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧
      (|deriv f t| ≤ L*a → ∃ w ≤ -(L^2)/2, HasDerivAt (deriv f) w t)) :
    a ≤ b := by
  let q := fun t => f t - arch L a t
  have hz : q 0 = 0 := by simp [q,arch,hf]
  have hp : Barrier q := by
    refine ⟨hc.sub (show Continuous (arch L a) from
      (fun t => (arch_deriv L a t).continuousAt) |> continuous_iff_continuousAt.mpr).continuousOn,
      hz.ge,by simpa [q,arch] using hg,?_⟩
    intro t ht _ hq
    obtain ⟨hd,hk⟩ := hh t ht
    have he : deriv q =ᶠ[𝓝 t] fun s => deriv f s - L*a*(1-2*s) := by
      filter_upwards [hd] with s hs
      exact (hs.hasDerivAt.sub (arch_deriv L a s)).deriv
    have hle : |deriv f t| ≤ L*a := by
      rw [he.eq_of_nhds] at hq
      rw [sub_eq_zero.mp hq,abs_mul,abs_of_nonneg (mul_nonneg hL.le ha)]
      exact mul_le_of_le_one_right (mul_nonneg hL.le ha)
        (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    obtain ⟨w,hw,hw'⟩ := hk hle
    have he' : HasDerivAt (fun s : ℝ => L*a*(1-2*s)) (-(2*L*a)) t := by
      convert (((hasDerivAt_id' t).const_mul 2).const_sub 1).const_mul (L*a) using 1
      ring
    refine ⟨?_,_,?_,(hw'.sub he').congr_of_eventuallyEq he⟩
    · filter_upwards [hd] with s hs
      exact hs.sub (arch_deriv L a s).differentiableAt
    · nlinarith only [hw,mul_le_mul_of_nonneg_left hsmall hL.le,pow_pos hL 2]
  have h := slope_from_barrier hp hz (hb.sub (arch_deriv L a 0))
  exact le_of_mul_le_mul_left (by linarith only [h] : L*a ≤ L*b) hL

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] {T : Tensor I M}
    {p : I.boundary M}

theorem Defining.quantitative (ρ : Defining T p) (hc : T.lower 1) :
    ∃ U ∈ 𝓝 (0:Space 4), ∃ ε > 0, ∀ z ∈ U, ∀ v : Space 4, ‖v‖ = 1 →
      |ρ.D z v| ≤ ε → ρ.Hρ z v < -(1:ℝ)/2 := by
  let N := {q : (Space 4 × ℝ) × Space 4 | q.1.2 < |ρ.D q.1.1 q.2|} ∪
    {q | ρ.Hρ q.1.1 q.2 < -(1:ℝ)/2}
  have hd : Continuous (fun q : (Space 4 × ℝ) × Space 4 => ρ.D q.1.1 q.2) :=
    ρ.dCont.comp (continuous_fst.fst.prodMk continuous_snd)
  have hh : Continuous (fun q : (Space 4 × ℝ) × Space 4 => ρ.Hρ q.1.1 q.2) :=
    ρ.hCont.comp (continuous_fst.fst.prodMk continuous_snd)
  have ho : IsOpen N := (isOpen_lt continuous_fst.snd hd.abs).union (isOpen_lt hh continuous_const)
  have hs : {((0:Space 4),(0:ℝ))} ×ˢ sphere (0:Space 4) 1 ⊆ N := by
    rintro ⟨q,v⟩ ⟨hq,hv⟩
    change q = (0,0) at hq
    subst q
    rw [mem_sphere,dist_zero_right] at hv
    by_cases he : ρ.D 0 v = 0
    · have hm : ρ.frame v ∈ PlaneAt p (T.ν p) := by
        rw [ρ.normal,neg_eq_zero] at he
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he
      right
      change ρ.Hρ 0 v < -(1:ℝ)/2
      rw [ρ.shape v hm]
      have h := hc p ⟨ρ.frame v,hm⟩
      change 1 * ‖ρ.frame v‖^2 ≤ _ at h
      rw [ρ.frame.norm_map,hv] at h
      linarith
    · exact Or.inl (abs_pos.mpr he)
  obtain ⟨U,V,hu,_,h₁,h₂,hs⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hs
  have hn := hu.mem_nhds (h₁ (mem_singleton _))
  rw [nhds_prod_eq] at hn
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hn
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ B := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hB] with r hr hb
    exact ⟨hr,hb⟩
  obtain ⟨ε,hε,hε'⟩ := ht.exists
  refine ⟨A,hA,ε,hε,?_⟩
  intro z hz v hv he
  have h := hs (show ((z,ε),v) ∈ U ×ˢ V from
    ⟨hAB (show (z,ε) ∈ A ×ˢ B from ⟨hz,hε'⟩),h₂ (by rwa [mem_sphere,dist_zero_right])⟩)
  exact (show ε < |ρ.D z v| ∨ ρ.Hρ z v < -(1:ℝ)/2 from h).resolve_left (not_lt.mpr he)

/-- 以终点为起点走向内部，长度 L 的曲线上定义函数的初导数为 Lb。
当坐标始终留在 U 中，b 至少为 min ε (L/8)。 -/
theorem Defining.angle_lower (ρ : Defining T p) (hc : T.lower 1) :
    ∃ U ∈ 𝓝 (0:Space 4), ∃ ε > 0, ∀ L b : ℝ, 0 < L →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → 0 ≤ f 1 →
      HasDerivAt f (L*b) 0 →
      (∀ t ∈ Ioo (0:ℝ) 1, ∃ z ∈ U, ∃ v : Space 4, ‖v‖ = 1 ∧
        (∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u) ∧ HasDerivAt f (L*ρ.D z v) t ∧
        HasDerivAt (deriv f) (L^2*ρ.Hρ z v) t) →
      min ε (L/8) ≤ b := by
  obtain ⟨U,hU,ε,hε,h⟩ := ρ.quantitative hc
  refine ⟨U,hU,ε,hε,?_⟩
  intro L b hL f hcont h₀ h₁ hd hf
  apply slope_bound hL (le_min hε.le (by positivity)) (min_le_right _ _) hcont h₀ h₁ hd
  intro t ht
  obtain ⟨z,hz,v,hv,hf',hd',hh⟩ := hf t ht
  refine ⟨hf',fun he => ⟨_,?_,hh⟩⟩
  rw [hd'.deriv,abs_mul,abs_of_pos hL] at he
  have he' := (le_of_mul_le_mul_left he hL).trans (min_le_left _ _)
  have hh' := mul_le_mul_of_nonneg_left (h z hz v hv he').le (sq_nonneg L)
  linarith only [hh']

end BoundaryArea.Four
