import BoundaryArea.Factor
import BoundaryArea.NullIndex

/-! 分段能量对变分参数的两次求导。区间端点不要求相邻两片的速度相同。 -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
namespace BoundaryArea.Radial

theorem diff_int {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → ℝ}
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) (s : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, G s t) s := by
  simp only [intervalIntegral.integral_of_le hab]
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod (isCompact_Icc (a:=a) (b:=b))).exists_bound_of_continuousOn hG.continuousOn
  have h₁ : IntegrableOn (F s) (Ioc a b) volume :=
    ((hF s).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h₂ : Continuous (G s) := hG.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C)
    (show (0:ℝ) < 1 from zero_lt_one)
    (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable)) h₁
    h₂.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    exact hC (x,t) ⟨ball_subset_closedBall hx,Ioc_subset_Icc_self ht⟩
  · exact Eventually.of_forall (fun t x _ => hd x t)

structure Density where
  value : ℝ → ℝ → ℝ
  first : ℝ → ℝ → ℝ
  second : ℝ → ℝ → ℝ
  c₀ : ∀ x, Continuous (value x)
  c₁ : Continuous (fun p : ℝ × ℝ => first p.1 p.2)
  c₂ : Continuous (fun p : ℝ × ℝ => second p.1 p.2)
  d₁ : ∀ x t, HasDerivAt (fun y => value y t) (first x t) x
  d₂ : ∀ x t, HasDerivAt (fun y => first y t) (second x t) x

namespace Density
variable (d e : Density) {a b s : ℝ}

def energy (a b x : ℝ) := ∫ t in a..b, d.value x t

theorem diff (hab : a ≤ b) (x : ℝ) :
    HasDerivAt (d.energy a b) (∫ t in a..b, d.first x t) x :=
  diff_int hab d.c₀ d.c₁ d.d₁ x

theorem second_minimum (ha : a ≤ s) (hb : s ≤ b)
    (hm : IsLocalMin (fun x => d.energy a s x + e.energy s b x) 0) :
    SecondAtMinimum ((∫ t in a..s, d.second 0 t) + ∫ t in s..b, e.second 0 t) := by
  have h x := (d.diff ha x).fun_add (e.diff hb x)
  refine ⟨_,hm,Eventually.of_forall (fun x => (h x).differentiableAt),?_⟩
  rw [show deriv (fun x => d.energy a s x + e.energy s b x) = _ from funext
    (fun x => (h x).deriv)]
  exact (diff_int ha (fun _ => d.c₁.comp (continuous_const.prodMk continuous_id))
    d.c₂ d.d₂ 0).fun_add
    (diff_int hb (fun _ => e.c₁.comp (continuous_const.prodMk continuous_id)) e.c₂ e.d₂ 0)

theorem at_unit (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, d.value 0 t = 1) :
    d.energy a b 0 = b-a := by
  unfold energy
  rw [intervalIntegral.integral_of_le hab,
    restrict_Ioc_eq_restrict_Icc,← restrict_Ioo_eq_restrict_Icc,
    setIntegral_congr_fun measurableSet_Ioo (show EqOn (d.value 0) (fun _ => 1) (Ioo a b) from h)]
  simp [Real.volume_real_Ioo,sub_nonneg.mpr hab]

end Density
end BoundaryArea.Radial
