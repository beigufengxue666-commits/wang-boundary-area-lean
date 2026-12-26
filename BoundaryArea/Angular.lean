import BoundaryArea
import BoundaryArea.Density
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# 极坐标换元后的比较
变化变量的测度恒等式仍是本文件的输入。未到达正则终点的方向权重取零。
在角测度上证明可积性、积分比较、取等时无遗漏以及全段 Jacobi 刚性。
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace BoundaryArea
open Radial

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} {m : ℕ} {t b : S → ℝ}

def areaWeight (X : U → S) (J : U → ℝ) (b : S → ℝ) (u : U) : ℝ≥0∞ :=
  ENNReal.ofReal (J u / b (X u))

/-- 正则射线的解析数据。用 J=0 记录未被换元使用的方向。
    areaFormula 为测度恒等式，未假定任何积分上界。 -/
structure Rays (σ : Measure U) (μ : Measure S) (m : ℕ) (t b : S → ℝ) where
  X : U → S
  J : U → ℝ
  mt : Measurable t
  mb : Measurable b
  mx : Measurable X
  mj : Measurable J
  areaFormula : μ = Measure.map X (σ.withDensity (areaWeight X J b))
  rays : ∀ᵐ u ∂σ, J u = 0 ∨
    (0 < t (X u) ∧ 0 < b (X u) ∧ b (X u) ≤ 1 ∧
      ∃ F : Frame m (2*t (X u)), F.RicNonneg ∧ J u = (F.jac (2*t (X u))).det)

namespace Rays
variable (r : Rays σ μ m t b)

def W := areaWeight r.X r.J b

lemma mw : Measurable r.W :=
  (r.mj.div (r.mb.comp r.mx)).ennreal_ofReal

lemma finiteW : ∀ᵐ u ∂σ, r.W u < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma ae_iff {p : S → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ u ∂σ, r.W u ≠ 0 → p (r.X u) := by
  conv_lhs => rw [r.areaFormula]
  rw [ae_map_iff r.mx.aemeasurable hp]
  exact ae_withDensity_iff (p := fun u => p (r.X u)) r.mw

include r in
lemma regular : ∀ᵐ x ∂μ, 0 < t x ∧ 0 < b x ∧ b x ≤ 1 := by
  refine (r.ae_iff (p := fun x => 0 < t x ∧ 0 < b x ∧ b x ≤ 1) ?_).mpr ?_
  · exact (measurableSet_lt measurable_const r.mt).inter
      ((measurableSet_lt measurable_const r.mb).inter (measurableSet_le r.mb measurable_const))
  · filter_upwards [r.rays] with u hu hw
    rcases hu with hz | ⟨ht, hb, hb1, _⟩
    · exact False.elim (hw (by simp [W, areaWeight, hz]))
    · exact ⟨ht, hb, hb1⟩

def pull (f : S → ℝ) (u : U) : ℝ := f (r.X u) * (r.W u).toReal

lemma integrable_iff {f : S → ℝ} (hf : Measurable f) :
    Integrable f μ ↔ Integrable (r.pull f) σ := by
  conv_lhs => rw [r.areaFormula]
  rw [integrable_map_measure hf.aestronglyMeasurable r.mx.aemeasurable]
  exact integrable_withDensity_iff r.mw r.finiteW

lemma integral_eq {f : S → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂μ) = ∫ u, r.pull f u ∂σ := by
  conv_lhs => rw [r.areaFormula]
  rw [integral_map r.mx.aemeasurable hf.aestronglyMeasurable]
  change (∫ u, f (r.X u) ∂σ.withDensity r.W) = _
  rw [integral_withDensity_eq_integral_toReal_smul r.mw r.finiteW]
  simp only [pull, smul_eq_mul, mul_comm]

/-- 取等方向的结论量化到每一个实现给定终点密度的正则标架。 -/
def Full (u : U) : Prop :=
  0 < t (r.X u) ∧ 0 < b (r.X u) ∧ r.W u ≠ 0 ∧
  r.J u = (2*t (r.X u))^m ∧
  (∃ F : Frame m (2*t (r.X u)), F.RicNonneg ∧ r.J u = (F.jac (2*t (r.X u))).det) ∧
  ∀ F : Frame m (2*t (r.X u)), F.RicNonneg → r.J u = (F.jac (2*t (r.X u))).det →
    ∀ s ∈ Icc 0 (2*t (r.X u)), F.jac s = s • (1 : Mat m)

/-- 权函数 q 在正则射线上的归一化值为 w(u)，即
    q(X(u))=(b(X(u))/(2t(X(u)))^m) w(u)。 -/
def Matches (q : S → ℝ) (w : U → ℝ) : Prop :=
  ∀ᵐ u ∂σ, r.J u ≠ 0 → q (r.X u) = b (r.X u) * w u / (2*t (r.X u))^m

variable {q : S → ℝ} {w : U → ℝ}

theorem pull_bound (hmatch : r.Matches q w) (hw : ∀ᵐ u ∂σ, 0 < w u) :
    ∀ᵐ u ∂σ, 0 ≤ r.pull q u ∧ r.pull q u ≤ w u ∧ (r.pull q u = w u → r.Full u) := by
  filter_upwards [r.rays, hmatch, hw] with u hu hm hp
  rcases hu with hz | ⟨ht, hb, _, F, hr, hj⟩
  · have hzero : r.pull q u = 0 := by simp [pull, W, areaWeight, hz]
    rw [hzero]
    exact ⟨le_rfl, hp.le, fun h => False.elim (hp.ne h)⟩
  have hL : 0 < 2*t (r.X u) := by positivity
  have hs : 2*t (r.X u) ∈ Icc 0 (2*t (r.X u)) := ⟨hL.le, le_rfl⟩
  have hj' := hj
  rw [F.jac_det] at hj'
  have hjp : 0 < r.J u := hj'.symm ▸ mul_pos (pow_pos hL m) (F.density_pos hs)
  have hw' : 0 < r.J u / b (r.X u) := div_pos hjp hb
  have hpull : r.pull q u = w u * F.density (2*t (r.X u)) := by
    unfold pull W areaWeight
    rw [hm hjp.ne', ENNReal.toReal_ofReal hw'.le, hj']
    field_simp
  rw [hpull]
  refine ⟨(mul_pos hp (F.density_pos hs)).le,
    mul_le_of_le_one_right hp.le (F.density_le hr hs), fun he => ?_⟩
  have hd : F.density (2*t (r.X u)) = 1 := mul_left_cancel₀ hp.ne' (by rw [mul_one]; exact he)
  rw [hd, mul_one] at hj'
  refine ⟨ht, hb, ENNReal.ofReal_ne_zero_iff.mpr hw', hj', ⟨F, hr, hj⟩, ?_⟩
  intro G hG hg s h
  exact G.jac_rigid hG hL (hg.symm.trans hj') h

theorem comparison (hq : Measurable q) (hmatch : r.Matches q w)
    (hw : ∀ᵐ u ∂σ, 0 < w u) (hi : Integrable w σ) :
    Integrable q μ ∧ (∫ x, q x ∂μ) ≤ ∫ u, w u ∂σ ∧
      ((∫ x, q x ∂μ) = ∫ u, w u ∂σ → ∀ᵐ u ∂σ, r.Full u) := by
  have h := r.pull_bound hmatch hw
  have hle : r.pull q ≤ᵐ[σ] w := h.mono fun _ e => e.2.1
  have hi' : Integrable (r.pull q) σ := by
    refine hi.mono' (((hq.comp r.mx).mul r.mw.ennreal_toReal).aestronglyMeasurable) ?_
    filter_upwards [h] with u hu
    change ‖r.pull q u‖ ≤ w u
    rw [Real.norm_of_nonneg hu.1]
    exact hu.2.1
  rw [r.integral_eq hq]
  refine ⟨(r.integrable_iff hq).mpr hi', integral_mono_ae hi' hi hle, fun he => ?_⟩
  filter_upwards [h, (integral_eq_iff_of_ae_le hi' hi hle).mp he] with u hu he'
  exact hu.2.2 he'

theorem constant_comparison [IsFiniteMeasure σ] {k : ℝ} (hk : 2^m = 2*k) :
    Integrable (polar m k t b) μ ∧
    (∫ x, polar m k t b x ∂μ) ≤ 2 * σ.real univ ∧
    ((∫ x, polar m k t b x ∂μ) = 2 * σ.real univ → ∀ᵐ u ∂σ, r.Full u) := by
  have hq : Measurable (polar m k t b) :=
    (r.mb.div measurable_const).div (r.mt.pow_const _)
  have hm : r.Matches (polar m k t b) (fun _ => 2) := by
    refine Eventually.of_forall fun u _ => ?_
    unfold polar
    rw [mul_pow, hk]
    ring
  have h := r.comparison hq hm (Eventually.of_forall fun _ => by norm_num) (integrable_const _)
  rw [integral_const, smul_eq_mul, mul_comm] at h
  exact h

end Rays
end BoundaryArea
