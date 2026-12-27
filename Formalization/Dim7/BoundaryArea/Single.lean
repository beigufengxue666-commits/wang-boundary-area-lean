import BoundaryArea.Balance
import BoundaryArea.Angular
import BoundaryArea.Hemisphere
import BoundaryArea.Shape

/-!
# 四维和六维，单极点比较
本文件没有使用 PoleInput 的散度界、角积分界、正则性或可积性。
几何输入在 Rays、BoundaryJet 和 Smoothing 中明确列出。
-/
noncomputable section
open MeasureTheory Set Filter Matrix
namespace BoundaryArea
open Radial
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {m : ℕ} {t b d : S → ℝ} {C : S → Mat m}
    {g : ℝ → ℝ} {k : ℝ}

/-- 余项保留实际权函数 g(t)，没有先把它替换成常数。 -/
def loss (m : ℕ) (g : ℝ → ℝ) (k : ℝ)
    (t b : S → ℝ) (C : S → Mat m) (x : S) : ℝ :=
  g (t x) * ((C x).trace - m) + (1/k) * defect m t b x

def SingleResult (r : Rays σ μ m t b) (g : ℝ → ℝ) (k : ℝ)
    (C : S → Mat m) (ω : ℝ) : Prop :=
  Integrable (loss m g k t b C) μ ∧
  μ.real univ + (∫ x, loss m g k t b C x ∂μ) ≤ ω ∧ μ.real univ ≤ ω ∧
  (μ.real univ = ω →
    (∀ᵐ x ∂μ, t x = b x ∧ C x = 1) ∧ (∀ᵐ u ∂σ, r.Full u ∧ t (r.X u) = b (r.X u)))

theorem single (r : Rays σ μ m t b) (s : Smoothing μ m d)
    (hc : ∀ᵐ x ∂μ, ConvexForm (C x)) (hm : Measurable fun x => (C x).trace)
    (hj : ∀ᵐ x ∂μ, BoundaryJet (C x) g (t x) (b x) (d x))
    (hg : ∀ z, 0 < z → 0 < g z) (mg : Measurable g)
    (hk : (2 : ℝ)^m = 2*k)
    (point : ∀ {u v : ℝ}, 0 < u → 0 < v → v ≤ 1 →
      E m g u v + (1/k)*(u-v)^2 ≤ v/k) :
    SingleResult r g k C (2 * σ.real univ) := by
  have kp : 0 < k := by linarith only [hk, show (0 : ℝ) < 2^m by positivity]
  have hip : 0 < 1/k := by positivity
  obtain ⟨hi, hω, he⟩ := r.constant_comparison hk
  have ml : Measurable (loss m g k t b C) :=
    ((mg.comp r.mt).mul (hm.sub measurable_const)).add
      (measurable_const.mul (((r.mt.sub r.mb).pow_const 2).div (r.mt.pow_const m)))
  have hdef (x : S) (ht : 0 < t x) : 0 ≤ defect m t b x :=
    div_nonneg (sq_nonneg _) (pow_pos ht _).le
  have hl : 0 ≤ᵐ[μ] loss m g k t b C := by
    filter_upwards [r.regular, hc] with x hx cx
    exact add_nonneg (mul_nonneg (hg _ hx.1).le (sub_nonneg.mpr cx.mean))
      (mul_nonneg hip.le (hdef _ hx.1))
  have hu : ∀ᵐ x ∂μ, 1 + d x + loss m g k t b C x ≤ polar m k t b x := by
    filter_upwards [r.regular, hc, hj] with x hx cx jx
    have hd := jx.loss cx hx.1 hx.2.1 (hg _ hx.1).le
    have h := div_le_div_of_nonneg_right (point hx.1 hx.2.1 hx.2.2) (pow_pos hx.1 m).le
    have hnew : 1 + D m (g (t x)) (deriv g (t x)) (t x) (b x) +
        (1/k) * defect m t b x ≤ polar m k t b x := by
      unfold polar
      refine le_trans (le_of_eq ?_) h
      unfold defect E
      have ht := hx.1
      field_simp
    unfold loss
    linarith only [hd, hnew]
  obtain ⟨_, il, gap, area, eq⟩ := balance s hi ml.aestronglyMeasurable hl hu hω
  refine ⟨il, gap, area, fun ha => ?_⟩
  obtain ⟨hp, hz, _, _⟩ := eq ha
  have heq : ∀ᵐ x ∂μ, t x = b x ∧ C x = 1 := by
    filter_upwards [r.regular, hc, hz] with x hx cx zx
    have hgx := hg _ hx.1
    change loss m g k t b C x = 0 at zx
    unfold loss at zx
    have h₁ := mul_nonneg hgx.le (sub_nonneg.mpr cx.mean)
    have h₂ := mul_nonneg hip.le (hdef _ hx.1)
    have hc' := (mul_eq_zero.mp (show g (t x)*((C x).trace-m) = 0 from
      by linarith only [zx, h₁, h₂])).resolve_left hgx.ne'
    have hd := (mul_eq_zero.mp (show 1/k * defect m t b x = 0 from
      by linarith only [zx, h₁, h₂])).resolve_left hip.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hd).resolve_right (pow_pos hx.1 m).ne')), cx.rigid (sub_eq_zero.mp hc')⟩
  refine ⟨heq, ?_⟩
  have ht : ∀ᵐ x ∂μ, t x = b x := heq.mono fun _ e => e.1
  have hm' := (r.ae_iff (p := fun x => t x = b x) (measurableSet_eq_fun r.mt r.mb)).mp ht
  filter_upwards [he hp, hm'] with u hfull hb
  exact ⟨hfull, hb hfull.2.2.1⟩

section Hemisphere

open Angle
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    {ν : Measure T} [ν.IsAddHaarMeasure] {l : T →L[ℝ] ℝ}

theorem comparison4 {C : S → Mat 3} (hl : l ≠ 0)
    (r : Rays (ν.toSphere.restrict (hemi l)) μ 3 t b) (s : Smoothing μ 3 d)
    (hc : ∀ᵐ x ∂μ, ConvexForm (C x)) (hm : Measurable fun x => (C x).trace)
    (hj : ∀ᵐ x ∂μ, BoundaryJet (C x) g4 (t x) (b x) (d x)) :
    SingleResult r g4 4 C (ν.toSphere.real univ) := by
  have h := single (k := 4) r s hc hm hj
    (fun z hz => by unfold g4; positivity)
    (measurable_const)
    (by norm_num) (fun ht hb hb1 => (endpoint4 ht hb hb1).1)
  rwa [hemi_half ν l hl] at h

theorem comparison6 {C : S → Mat 5} (hl : l ≠ 0)
    (r : Rays (ν.toSphere.restrict (hemi l)) μ 5 t b) (s : Smoothing μ 5 d)
    (hc : ∀ᵐ x ∂μ, ConvexForm (C x)) (hm : Measurable fun x => (C x).trace)
    (hj : ∀ᵐ x ∂μ, BoundaryJet (C x) g6 (t x) (b x) (d x)) :
    SingleResult r g6 16 C (ν.toSphere.real univ) := by
  have h := single (k := 16) r s hc hm hj
    (fun z hz => by unfold g6; positivity)
    (measurable_const.add (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
    (by norm_num) (fun ht hb hb1 => (endpoint6 ht hb hb1).1)
  rwa [hemi_half ν l hl] at h

end Hemisphere
end BoundaryArea
