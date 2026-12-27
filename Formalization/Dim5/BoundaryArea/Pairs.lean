import BoundaryArea.Angular
import BoundaryArea.Balance
import BoundaryArea.Shape

/-!
# 两端平均与面积差
联合角测度为 μ ⊗ σ。几何应用中 σ 是内向半球测度，a 是内向余弦。
允许有一个只在积分意义下非负的附加项 L，以覆盖八维的谱项。
-/
noncomputable section
open MeasureTheory Set Filter Matrix
namespace BoundaryArea.Two
open Radial
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {m : ℕ} {t b d L : S × S → ℝ} {a : U → ℝ} {w : ℝ → ℝ} {ω : ℝ}

def avg (f : S × S → ℝ) (x : S × S) := (f x + f x.swap)/2

theorem ae_swap {P : S × S → Prop} (hp : ∀ᵐ x ∂μ.prod μ, P x) :
    ∀ᵐ x ∂μ.prod μ, P x.swap :=
  Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp

theorem average {f : S × S → ℝ} (hi : Integrable f (μ.prod μ)) :
    Integrable (avg f) (μ.prod μ) ∧ (∫ x, avg f x ∂μ.prod μ) = ∫ x, f x ∂μ.prod μ := by
  have hs : Integrable (fun x : S × S => f x.swap) (μ.prod μ) := hi.swap
  refine ⟨(hi.add hs).div_const 2, ?_⟩
  unfold avg
  rw [integral_div, integral_add hi hs, integral_prod_swap]
  ring

theorem area_prod (μ : Measure S) [IsFiniteMeasure μ] :
    (μ.prod μ).real univ = μ.real univ * μ.real univ := by
  rw [← univ_prod_univ, measureReal_prod_prod]

/-- 半球上待核验的是显式一元权的归一化，与流形 M 的面积无关。 -/
structure Normalized (σ : Measure U) (a : U → ℝ) (m : ℕ) (w : ℝ → ℝ) (ω : ℝ) : Prop where
  measurable : Measurable w
  pos : ∀ᵐ u ∂σ, 0 < 2^m * w (a u)
  int : Integrable (fun u => 2^m * w (a u)) σ
  norm : (∫ u, 2^m * w (a u) ∂σ) = ω

def kernel (m : ℕ) (w : ℝ → ℝ) (t b : S × S → ℝ) (x : S × S) :=
  b x * w (b x.swap) / t x ^ m

variable (r : Rays (μ.prod σ) (μ.prod μ) m t b)

def Initial (r : Rays (μ.prod σ) (μ.prod μ) m t b) (a : U → ℝ) : Prop :=
  ∀ᵐ u ∂μ.prod σ, r.J u ≠ 0 → (r.X u).1 = u.1 ∧ b (r.X u).swap = a u.2

theorem angular (ha : Initial r a) (hw : Normalized σ a m w ω) :
    Integrable (kernel m w t b) (μ.prod μ) ∧
    (∫ x, kernel m w t b x ∂μ.prod μ) ≤ μ.real univ * ω ∧
    ((∫ x, kernel m w t b x ∂μ.prod μ) = μ.real univ * ω →
      ∀ᵐ u ∂μ.prod σ, r.Full u) := by
  have hq : Measurable (kernel m w t b) :=
    (r.mb.mul (hw.measurable.comp (r.mb.comp measurable_swap))).div (r.mt.pow_const m)
  have hm : r.Matches (kernel m w t b) (fun u => 2^m * w (a u.2)) := by
    filter_upwards [ha] with u hu hn
    unfold kernel
    rw [(hu hn).2, mul_pow]
    have hh : (2 : ℝ)^m ≠ 0 := by positivity
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    calc
      _ = b (r.X u) * w (a u.2) * (t (r.X u)^m)⁻¹ * (2^m * (2^m : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ hh, mul_one]
      _ = _ := by ring
  have hpos : ∀ᵐ u ∂μ.prod σ, 0 < 2^m * w (a u.2) :=
    Measure.quasiMeasurePreserving_snd.ae hw.pos
  have h := r.comparison hq hm hpos (hw.int.comp_snd μ)
  have he : (∫ u, 2^m * w (a u.2) ∂μ.prod σ) = μ.real univ * ω := by
    rw [integral_fun_snd (fun y => 2^m * w (a y)), hw.norm, smul_eq_mul]
  rw [he] at h
  exact h

/-- 满测方向上取得正确弦长、两端余弦以及整个 Jacobi 张量。 -/
def AllRays (r : Rays (μ.prod σ) (μ.prod μ) m t b) (a : U → ℝ) : Prop :=
  ∀ᵐ p ∂μ, ∀ᵐ θ ∂σ, r.Full (p, θ) ∧ (r.X (p, θ)).1 = p ∧
    t (r.X (p, θ)) = a θ ∧ b (r.X (p, θ)) = a θ

theorem all_rays (ha : Initial r a)
    (hs : ∀ᵐ x ∂μ.prod μ, t x.swap = t x)
    (ht : ∀ᵐ x ∂μ.prod μ, t x = b x)
    (hf : ∀ᵐ u ∂μ.prod σ, r.Full u) : AllRays r a := by
  have h₁ : ∀ᵐ x ∂μ.prod μ, t x = b x.swap := by
    filter_upwards [hs, ae_swap ht] with x hx hy
    exact hx.symm.trans hy
  have he := (r.ae_iff (p := fun x => t x = b x) (measurableSet_eq_fun r.mt r.mb)).mp ht
  have he' := (r.ae_iff (p := fun x => t x = b x.swap)
    (measurableSet_eq_fun r.mt (r.mb.comp measurable_swap))).mp h₁
  apply Measure.ae_ae_of_ae_prod (p := fun u => r.Full u ∧ (r.X u).1 = u.1 ∧
    t (r.X u) = a u.2 ∧ b (r.X u) = a u.2)
  filter_upwards [hf, ha, he, he'] with u fu hu h₁' h₂'
  have hne : r.J u ≠ 0 := by
    rw [fu.2.2.2.1]
    exact (pow_pos (mul_pos (by norm_num) fu.1) _).ne'
  have hθ := hu hne
  have hw := fu.2.2.1
  have h := (h₂' hw).trans hθ.2
  exact ⟨fu, hθ.1, h, (h₁' hw).symm.trans h⟩

end BoundaryArea.Two
