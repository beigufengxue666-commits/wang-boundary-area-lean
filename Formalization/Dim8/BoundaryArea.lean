import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 四至八维边界面积比较，Lean 4 核验

对应《四至八维边界面积猜想的证明思路与完整逐式推导》。
使用 ℝ、deriv 和 Bochner 积分。角积分和散度比较作为显式输入。
下面的方法不把任何带边流形的几何比较当作 Lean 的内置公理。
-/
noncomputable section
open MeasureTheory Set Filter
open scoped MeasureTheory

namespace BoundaryArea

/-- t 为半弦长，z 为一端的法向余弦，g 和 g' 是同一点的权与导数。 -/
def D (m : ℕ) (g g' t z : ℝ) : ℝ :=
  g * ((m : ℝ) / (2*t*z) - ((m : ℝ)-1) - 1/z^2) + g'/2 * (1/z-z)

def E (m : ℕ) (g : ℝ → ℝ) (t z : ℝ) : ℝ :=
  t^m * (1 + D m (g t) (deriv g t) t z)

def g4 (_ : ℝ) : ℝ := 1/2
def g6 (t : ℝ) : ℝ := 1/4 + 1/(8*t^2)

/-- 第 08 讲。选取 φ(b) = 1/b 恰好消去未知的法向 Hessian 分量 B。 -/
theorem cancel_normal {b : ℝ} (hb : 0 < b) (lap H C B : ℝ) :
    (1/b) * (lap - H*b - B) - (1/b^2) * (-b*B + C) =
    lap/b - H - C/b^2 := by
  field_simp
  ring

/-- 第 09 讲。输入三项几何估计，输出散度的逐点上界。 -/
theorem divergence_bound (m : ℕ) {g g' t b lap H C : ℝ}
    (hg : 0 ≤ g) (hb : 0 < b) (ht : 0 < t)
    (hlap : lap ≤ m / (2*t)) (hC : 1-b^2 ≤ C) :
    g * (lap/b - H - C/b^2) + (g'/(2*b)) * (1-b^2) + g*(H-m) ≤
      D m g g' t b := by
  have h₁ := div_le_div_of_nonneg_right hlap hb.le
  have h₂ := div_le_div_of_nonneg_right hC (sq_nonneg b)
  have h : 0 ≤ g * ((m/(2*t)/b - lap/b) + (C/b^2 - (1-b^2)/b^2)) :=
    mul_nonneg hg (add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
  rw [← sub_nonneg]
  convert h using 1
  unfold D
  field_simp
  ring

/-! ## 第 4 节。直接从原式计算，均不要求 t ≤ 1。 -/

theorem deriv_g6 {t : ℝ} (ht : 0 < t) : deriv g6 t = -1/(4*t^3) := by
  have hd := ((hasDerivAt_id' t).fun_pow 2).const_mul (8 : ℝ)
  have hu := (hasDerivAt_const t (1 : ℝ)).fun_div hd (by
    change 8*t^2 ≠ 0
    positivity)
  have hg := (hasDerivAt_const t (1/4 : ℝ)).fun_add hu
  unfold g6
  rw [hg.deriv]
  norm_num
  field_simp
  ring

theorem g6_lower {t : ℝ} (ht : 0 < t) : 1/4 ≤ g6 t := by
  unfold g6
  exact le_add_of_nonneg_right (by positivity)

/-- 式 (4.1)。 -/
theorem identity4 {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    z/4 - E 3 g4 t z = (t-z)^2 * (z+2*t) / (4*z^2) := by
  have hd : deriv g4 t = 0 := (hasDerivAt_const t (1/2 : ℝ)).deriv
  unfold E
  rw [hd]
  unfold D g4
  norm_num
  field_simp
  ring

/-- 式 (4.2)。 -/
theorem identity6 {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    z/16 - E 5 g6 t z = (t-z)^2 * (z + 2*t*(2*t^2-z*t+1)) / (16*z^2) := by
  unfold E
  rw [deriv_g6 ht]
  unfold D g6
  norm_num
  field_simp
  ring

/-- 两个维数的公共余量。多出来的严格正因子强制等号时 t = z。 -/
private theorem positive_gap {t z k e P : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hk : 0 < k) (hP : z < P)
    (hid : z/k - e = (t-z)^2*P/(k*z^2)) :
    e + (1/k)*(t-z)^2 ≤ z/k ∧ (e + (1/k)*(t-z)^2 = z/k ↔ t = z) := by
  have hsub : z^2 < P := lt_of_le_of_lt (by nlinarith) hP
  have hid' : z/k - (e + (1/k)*(t-z)^2) = (t-z)^2 * (P-z^2)/(k*z^2) := by
    rw [← sub_sub, hid]
    field_simp
  by_cases h : t = z
  · rw [h, sub_self] at hid'
    have hEq : e = z/k := by simpa [sub_eq_zero, eq_comm] using hid'
    simp [h, hEq]
  · have hsq : 0 < (t-z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have hlt : e + (1/k)*(t-z)^2 < z/k :=
      sub_pos.mp (by rw [hid']; exact div_pos (mul_pos hsq (sub_pos.mpr hsub)) (by positivity))
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

theorem endpoint4 {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1) :
    E 3 g4 t z + (1/4)*(t-z)^2 ≤ z/4 ∧
    (E 3 g4 t z + (1/4)*(t-z)^2 = z/4 ↔ t = z) :=
  positive_gap (P := z+2*t) hz hz1 (by norm_num) (by linarith) (identity4 ht hz)

theorem endpoint6 {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1) :
    E 5 g6 t z + (1/16)*(t-z)^2 ≤ z/16 ∧
    (E 5 g6 t z + (1/16)*(t-z)^2 = z/16 ↔ t = z) := by
  have hp : 0 < 2*t^2-z*t+1 := by
    nlinarith [sq_nonneg (t-z/4), mul_nonneg hz.le (sub_nonneg.mpr hz1)]
  apply positive_gap hz hz1 (by norm_num) _ (identity6 ht hz)
  exact lt_add_of_pos_right _ (by positivity)


/-! ## 固定一个极点时的积分比较
μ 表示边界面积测度。t、b 在非正则点如何赋值都不影响结论。
C 是曲率余项，ω 是单位球面的面积。两个几何输入分别是 divGeom 和 polarGeom。
-/

section OnePole
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {t b : S → ℝ} {ω C : ℝ}

def defect (m : ℕ) (t b : S → ℝ) (x : S) : ℝ := (t x - b x)^2 / t x ^ m

def corrected (m : ℕ) (g : ℝ → ℝ) (t b : S → ℝ) (x : S) : ℝ :=
  1 + D m (g (t x)) (deriv g (t x)) (t x) (b x)

def polar (m : ℕ) (k : ℝ) (t b : S → ℝ) (x : S) : ℝ := b x/k / t x ^ m

/-- 几何计算所需的假设，尤其把两个几何积分不等式分别列出。 -/
structure PoleInput (μ : Measure S) (m : ℕ) (g : ℝ → ℝ) (k : ℝ)
    (t b : S → ℝ) (ω C : ℝ) : Prop where
  regular : ∀ᵐ x ∂μ, 0 < t x ∧ 0 < b x ∧ b x ≤ 1
  corrected_int : Integrable (corrected m g t b) μ
  defect_int : Integrable (defect m t b) μ
  polar_int : Integrable (polar m k t b) μ
  divGeom : μ.real univ + C ≤ ∫ x, corrected m g t b x ∂μ
  polarGeom : (∫ x, polar m k t b x ∂μ) ≤ ω

theorem area_one_pole {m : ℕ} {g : ℝ → ℝ} {k : ℝ}
    (data : PoleInput μ m g k t b ω C)
    (bound : ∀ {u v : ℝ}, 0 < u → 0 < v → v ≤ 1 →
      E m g u v + (1/k)*(u-v)^2 ≤ v/k) :
    μ.real univ + C + (1/k) * (∫ x, defect m t b x ∂μ) ≤ ω := by
  have hstep : (fun x => corrected m g t b x + (1/k) * defect m t b x)
      ≤ᵐ[μ] polar m k t b := by
    filter_upwards [data.regular] with x hx
    have ht := pow_pos hx.1 m
    have h := div_le_div_of_nonneg_right (bound hx.1 hx.2.1 hx.2.2) ht.le
    change corrected m g t b x + 1/k * defect m t b x ≤ polar m k t b x
    unfold polar
    refine le_trans (le_of_eq ?_) h
    unfold corrected defect E
    field_simp
  have h := integral_mono_ae (data.corrected_int.add (data.defect_int.const_mul (1/k)))
      data.polar_int hstep
  simp only [Pi.add_apply] at h
  rw [integral_add data.corrected_int (data.defect_int.const_mul (1/k)), integral_const_mul] at h
  exact (add_le_add data.divGeom (le_refl _)).trans (h.trans data.polarGeom)

/-- 四维的定量面积上界，C 对应 (1/2)∫(H−3)。 -/
theorem area4 (data : PoleInput μ 3 g4 4 t b ω C) :
    μ.real univ + C + (1/4) * (∫ x, (t x-b x)^2 / t x ^ 3 ∂μ) ≤ ω :=
  area_one_pole data (fun ht hb hb1 => (endpoint4 ht hb hb1).1)

/-- 六维的定量面积上界，C 对应 (1/4)∫(H−5)。 -/
theorem area6 (data : PoleInput μ 5 g6 16 t b ω C) :
    μ.real univ + C + (1/16) * (∫ x, (t x-b x)^2 / t x ^ 5 ∂μ) ≤ ω :=
  area_one_pole data (fun ht hb hb1 => (endpoint6 ht hb hb1).1)

/-- 面积取等迫使曲率余项消失，且 t=b 几乎处处。这里尚未推到等距刚性。 -/
theorem area_and_equality {m : ℕ} {g : ℝ → ℝ} {k : ℝ}
    (data : PoleInput μ m g k t b ω C) (hC : 0 ≤ C) (hk : 0 < k)
    (gap : μ.real univ + C + (1/k) * (∫ x, defect m t b x ∂μ) ≤ ω) :
    μ.real univ ≤ ω ∧ (μ.real univ = ω → C = 0 ∧ t =ᵐ[μ] b) := by
  have hn : 0 ≤ᵐ[μ] defect m t b := by
    filter_upwards [data.regular] with x hx
    exact div_nonneg (sq_nonneg _) (pow_pos hx.1 m).le
  have hi := integral_nonneg_of_ae hn
  have hki : 0 < 1/k := by positivity
  have hp := mul_nonneg hki.le hi
  refine ⟨by linarith, fun he => ⟨by linarith, ?_⟩⟩
  have hzero : (∫ x, defect m t b x ∂μ) = 0 := by
    by_contra h
    have hpos := mul_pos hki (lt_of_le_of_ne hi (Ne.symm h))
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn data.defect_int).mp hzero
  filter_upwards [data.regular, hz] with x hx heq
  change (t x-b x)^2 / t x^m = 0 at heq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp heq).resolve_right (pow_pos hx.1 m).ne'))

theorem area4_and_equality (data : PoleInput μ 3 g4 4 t b ω C) (hC : 0 ≤ C) :
    μ.real univ ≤ ω ∧ (μ.real univ = ω → C = 0 ∧ t =ᵐ[μ] b) :=
  area_and_equality data hC (by norm_num) (area4 data)

theorem area6_and_equality (data : PoleInput μ 5 g6 16 t b ω C) (hC : 0 ≤ C) :
    μ.real univ ≤ ω ∧ (μ.real univ = ω → C = 0 ∧ t =ᵐ[μ] b) :=
  area_and_equality data hC (by norm_num) (area6 data)

end OnePole

/-! ## 双点比较与第 5 节的两组常数 -/

/-- 将单端估计合成一条双点估计。ea 对应 z=a，eb 对应 z=b。 -/
theorem exchange {t a b wa wb ea eb pa pb d : ℝ}
    (ha : ea + d*(t-a)^2 + pa ≤ a*wa)
    (hb : eb + d*(t-b)^2 + pb ≤ b*wb)
    (hx : (a-b)*(wa-wb) ≤ pa+pb) :
    ea + eb + d*((t-a)^2+(t-b)^2) ≤ b*wa+a*wb := by
  linarith only [ha, hb, hx]

/-- 第 22 讲。短弦取 r=t，长弦取 r=1。 -/
theorem glue {t z r w e er p δ : ℝ} (hd : 0 < δ)
    (hs : er + δ*(r-z)^2 + p ≤ z*w)
    (hl : e + (1/25)*(t-r)^2 ≤ er) :
    e + (δ/(1+25*δ))*(t-z)^2 + p ≤ z*w := by
  have hh : 0 < 1+25*δ := by positivity
  have h : δ/(1+25*δ)*(t-z)^2 ≤ 1/25*(t-r)^2+δ*(r-z)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    linarith only [sq_nonneg (t-r-25*δ*(r-z))]
  linarith only [h, hl, hs]

def pay5 (r z : ℝ) : ℝ := 3/50*(r-z)^2
def pay7 (r z : ℝ) : ℝ := if z ≤ 3/5 then 17/2500*(r-z)^2 else 0

/-- 五维单端差商下界。G, G', w', W 的界来自正文第 5 节的级数分析。 -/
theorem short5 {t z G G' wp W : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1)
    (hG : 21/100 ≤ G) (hG' : G' ≤ 271/1000)
    (hw : -(54/1000)*t ≤ wp) (hW : -(27/1000) ≤ W) :
    39/500*z^2 ≤ t*G + z/2*(G-t*G') + z^2*wp + z^3*W := by
  have h1 := mul_nonneg ht.le (sub_nonneg.mpr hG)
  have h2 := mul_nonneg hz.le (sub_nonneg.mpr hG)
  have h3 := mul_nonneg (mul_nonneg hz.le ht.le) (sub_nonneg.mpr hG')
  have h4 := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hw)
  have h5 := mul_nonneg (pow_nonneg hz.le 3) (sub_nonneg.mpr hW)
  have h6 : z^2 ≤ z := by nlinarith
  have h7 : z^3 ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_left hz1 (sq_nonneg z)]
  linarith only [h1, h2, h3, h4, h5, ht, h6, h7,
    mul_le_mul_of_nonneg_left hz1 ht.le, mul_le_mul_of_nonneg_left h6 ht.le]

/-- 七维角度差。L₁ 是 z=1 时的差商，h1 为正文的一元余项估计。 -/
theorem short7 {t z G wp W W1 L1 : ℝ}
    (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1)
    (hG : 0 ≤ G) (hw : wp ≤ 34/10000) (hW : W1 ≤ W)
    (hW1 : W1 ≤ -(13/1000)) (h1 : 7/10000 ≤ L1) :
    (7/10000 + (if z ≤ 3/5 then 17/2500 else 0)) * z^2 ≤
      z*L1 + (1-z)*t*G - z*(1-z)*wp + z^3*W - z*W1 := by
  have hzz : 0 ≤ z*(1-z) := mul_nonneg hz.le (sub_nonneg.mpr hz1)
  have hbase : z*(7/10000) + 96/10000*z*(1-z) ≤
      z*L1 + (1-z)*t*G - z*(1-z)*wp + z^3*W - z*W1 := by
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) ht.le) hG
    have hq := mul_nonneg (pow_nonneg hz.le 3) (sub_nonneg.mpr hW)
    have hr := mul_nonneg (mul_nonneg hzz (show 0 ≤ 1+z by positivity))
      (sub_nonneg.mpr hW1)
    linarith only [mul_le_mul_of_nonneg_left h1 hz.le, hp, hq, hr,
      mul_le_mul_of_nonneg_left hw hzz, mul_nonneg hzz hz.le]
  apply le_trans _ hbase
  split
  · rename_i h
    nlinarith only [mul_le_mul_of_nonneg_left h hz.le, hz]
  · nlinarith only [hzz]

/-- 用短弦的 0.078 和长弦下降量拼出五维常数。 -/
theorem pair5 {t r a b wa wb ea eb ra rb : ℝ}
    (ha : ra + 39/500*(r-a)^2 ≤ a*wa)
    (hb : rb + 39/500*(r-b)^2 ≤ b*wb)
    (hla : ea + 1/25*(t-r)^2 ≤ ra)
    (hlb : eb + 1/25*(t-r)^2 ≤ rb)
    (hangle : (a-b)*(wa-wb) ≤ 3/100*(a-b)^2) :
    ea+eb+9/725*((t-a)^2+(t-b)^2) ≤ b*wa+a*wb := by
  have he : ∀ {z w e f : ℝ}, f + 39/500*(r-z)^2 ≤ z*w →
      e + 1/25*(t-r)^2 ≤ f → e + 9/725*(t-z)^2 + pay5 r z ≤ z*w := by
    intro z w e f hs hl
    have h := glue (p := pay5 r z) (δ := 9/500) (z := z) (w := w)
      (by norm_num) (by unfold pay5; linarith only [hs]) hl
    norm_num at h
    exact h
  apply exchange (he ha hla) (he hb hlb)
  unfold pay5
  linarith only [hangle, sq_nonneg (2*r-a-b)]

/-- 七维只在两个角都小的时候扣交换项。 -/
theorem pair7 {t r a b wa wb ea eb ra rb : ℝ}
    (ha : ra + (7/10000 + (if a ≤ 3/5 then 17/2500 else 0))*(r-a)^2 ≤ a*wa)
    (hb : rb + (7/10000 + (if b ≤ 3/5 then 17/2500 else 0))*(r-b)^2 ≤ b*wb)
    (hla : ea + 1/25*(t-r)^2 ≤ ra)
    (hlb : eb + 1/25*(t-r)^2 ≤ rb)
    (hangle : (a-b)*(wa-wb) ≤ 17/5000*(a-b)^2)
    (hlarge : 3/5 < a ∨ 3/5 < b → (a-b)*(wa-wb) ≤ 0) :
    ea+eb+7/10175*((t-a)^2+(t-b)^2) ≤ b*wa+a*wb := by
  have he : ∀ {z w e f : ℝ}, f + (7/10000 + (if z ≤ 3/5 then 17/2500 else 0))*(r-z)^2 ≤ z*w →
      e + 1/25*(t-r)^2 ≤ f → e + 7/10175*(t-z)^2 + pay7 r z ≤ z*w := by
    intro z w e f hs hl
    have hpay : f + 7/10000*(r-z)^2 + pay7 r z ≤ z*w := by
      unfold pay7
      split_ifs at hs ⊢ <;> linarith only [hs]
    have h := glue (by norm_num) hpay hl
    norm_num at h
    exact h
  apply exchange (he ha hla) (he hb hlb)
  by_cases ha' : a ≤ 3/5
  · by_cases hb' : b ≤ 3/5
    · simp only [pay7, if_pos ha', if_pos hb']
      linarith only [hangle, sq_nonneg (2*r-a-b)]
    · apply le_trans (hlarge (Or.inr (lt_of_not_ge hb')))
      simp only [pay7, if_pos ha', if_neg hb']
      positivity
  · apply le_trans (hlarge (Or.inl (lt_of_not_ge ha')))
    unfold pay7
    split_ifs <;> positivity

/-! ## 第 6 节。八维的均值修正。u 和 v 是 ψ(t) 和 ψ'(t)，μ 固定。 -/

def X8 (t z μ : ℝ) := 4*t^2*(1-z^2) - 7*(1-2*t^2-μ)^2

def F8 (t z u v μ : ℝ) :=
  t^7 * (625/2 + D 7 (u-62*μ*t^2+31*μ^2*t^4) (v-124*μ*t+124*μ^2*t^3) t z
    + (31/2)*X8 t z μ)

def Y8 (t z : ℝ) := 7 - 2 * D 7 (t^4) (4*t^3) t z
def ξ8 (t z : ℝ) := 7/2 - t/z + t*z
def R8 (t z : ℝ) := 4*t^2*ξ8 t z ^ 2 / Y8 t z

private theorem y8_pos {t z : ℝ} (ht : 0 < t) (hz : 0 < z) : 0 < Y8 t z := by
  have h : D 7 (t^4) (4*t^3) t z =
      -(t^2/z-11*t/4)^2 - 6*(t^2-121/192)^2 + 14641/6144 - 2*t^3*z := by
    unfold D
    norm_num
    field_simp
    ring
  unfold Y8
  rw [h]
  linarith only [sq_nonneg (t^2/z-11*t/4), sq_nonneg (t^2-121/192),
    show 0 < t^3*z by positivity]

private theorem mean8_identity {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (u v μ : ℝ) :
    F8 t z u v μ - F8 t z u v 0 =
      31/2*t^7*(4*(1-t/z)*ξ8 t z*μ - Y8 t z*μ^2) := by
  unfold F8 X8 ξ8 Y8 D
  norm_num
  field_simp
  ring

/-- 式 (6.5)。允许每个极点使用自己的平均值。 -/
theorem mean8 {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (u v μ : ℝ) :
    F8 t z u v μ ≤ F8 t z u v 0 + (31/2)*t^5*(t-z)^2/z^2*R8 t z := by
  have hy := y8_pos ht hz
  have hid : F8 t z u v 0 + (31/2)*t^5*(t-z)^2/z^2*R8 t z - F8 t z u v μ =
      (31/2)*t^7/Y8 t z * (Y8 t z*μ-2*(1-t/z)*ξ8 t z)^2 := by
    rw [show F8 t z u v μ = F8 t z u v 0 +
          31/2*t^7*(4*(1-t/z)*ξ8 t z*μ - Y8 t z*μ^2)
        from by linarith only [mean8_identity ht hz u v μ]]
    unfold R8
    field_simp
    ring
  rw [← sub_nonneg, hid]
  positivity

/-- 八维短弦的交换平方，对任意角权成立。 -/
theorem exchange8 (a b wa wb t wt : ℝ) :
    (a-b)*(wa-wb) ≤ (wa-wt+7*(a-t))^2/14 + (wb-wt+7*(b-t))^2/14 := by
  linarith only [sq_nonneg (wa-wt+7*(a-t) + (wb-wt+7*(b-t))),
    sq_nonneg (wa-wb-7*(a-b))]

/-- 长弦用另一种交换项。 -/
theorem exchange8_long {a b wa wb : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hwa : wa ≤ 8) (hwb : wb ≤ 8) :
    (a-b)*(wa-wb) ≤ (1-a)*(8-wa) + (1-b)*(8-wb) := by
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hwb),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hwa)]

/-- 八维归一化后权重的下界。 -/
theorem weight8 {u : ℝ} (hu : 104/3 ≤ u) (μ t : ℝ) :
    22/1875 ≤ (u - 62*μ*t^2 + 31*μ^2*t^4)/(625/2) := by
  linarith only [hu, sq_nonneg (μ*t^2-1)]

/-- 将正文式 (6.5) 的上界代回两端，再除以 N=625/2。
    h₁ 和 h₂ 是第 7、8 节尚须分别建立的单端比较（已用 κ≥12）。
    hswap 可用 exchange8 或 exchange8_long 提供。 -/
theorem pair8 {t a b wa wb u v μa μb pa pb : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h₁ : F8 t a u v 0 + 31/2*t^5*(t-a)^2/a^2*R8 t a + 12/28*(t-a)^2 + pa ≤ a*wa)
    (h₂ : F8 t b u v 0 + 31/2*t^5*(t-b)^2/b^2*R8 t b + 12/28*(t-b)^2 + pb ≤ b*wb)
    (hswap : (a-b)*(wa-wb) ≤ pa+pb) :
    F8 t a u v μa/(625/2) + F8 t b u v μb/(625/2) +
      12/8750*((t-a)^2+(t-b)^2) ≤ b*(wa/(625/2)) + a*(wb/(625/2)) := by
  have h₃ : F8 t a u v μa + 12/28*(t-a)^2 + pa ≤ a*wa :=
    (add_le_add (add_le_add (mean8 ht ha u v μa) (le_refl _)) (le_refl _)).trans h₁
  have h₄ : F8 t b u v μb + 12/28*(t-b)^2 + pb ≤ b*wb :=
    (add_le_add (add_le_add (mean8 ht hb u v μb) (le_refl _)) (le_refl _)).trans h₂
  linarith only [exchange h₃ h₄ hswap]

/-! ## 第 7.8 节。由 H₃,H₄ 和原配方直接核验两个余项 U+ZW。 -/

def H3 (x : ℝ) :=
  -70*(x+4/9)*x^2 - 164*(2/3)*x^3 +
    2*(7*x/3+4/9)*(-10*(1+2*x)) + 2*(2/3)*(-10*(1+x+x^2))

def H4 (x : ℝ) :=
  217*(x+4/9)*x^3 - 14*(2/3)*x^4 +
    2*(7*x/3+4/9)*(21*(1+2*x+3*x^2)) + 2*(2/3)*(21*(1+x)*(1+x^2))

def U (x : ℝ) :=
  4*H3 x - (138+203*x)*(9/8+5*x/4)^2 +
    2*(128+680*x/3+415*x^2)*(9/8+5*x/4)
def W (x : ℝ) := 4*H4 x - (128+680*x/3+415*x^2)*(9/8+5*x/4)^2

/-- M(Z) 作用在任意向量 (p,q) 上的二次型。 -/
def matrixForm (Z p q : ℝ) :=
  (28-27*Z)*p^2 + 2*(112-89*Z)*p*q + (475+130*Z)*q^2

theorem matrix_lower {Z : ℝ} (hz : 0 ≤ Z) (hz1 : Z ≤ 1) (p q : ℝ) :
    p^2/8 ≤ matrixForm Z p q := by
  have h0 : p^2/8 ≤ matrixForm 0 p q := by
    unfold matrixForm
    linarith only [sq_nonneg (475*q+112*p), sq_nonneg p]
  have h1 : p^2/8 ≤ matrixForm 1 p q := by
    unfold matrixForm
    linarith only [sq_nonneg (605*q+23*p), sq_nonneg p]
  have hlin : matrixForm Z p q = (1-Z)*matrixForm 0 p q + Z*matrixForm 1 p q := by
    unfold matrixForm
    ring
  rw [hlin]
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz1),
    mul_le_mul_of_nonneg_left h1 hz]

def diag8 (Z l : ℝ) := 94598 + 858*l + Z*(26241*l^2+43898*l-43435)

/-- 从原始高次余项到二次型，σ=2ζ−1 而 l=1+2ζ。 -/
theorem matrix_identity (x Z : ℝ) :
    2304*(U x + Z*W x) =
    (5608-5404*Z) + 2*(22360-17766*Z)*(2*x-1) + diag8 Z (1+2*x)*(2*x-1)^2 := by
  unfold U W H3 H4 diag8
  ring

theorem matrix_comparison {x Z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ Z) (hz1 : Z ≤ 1) :
    200*matrixForm Z 1 (-|2*x-1|) ≤ 2304*(U x + Z*W x) := by
  rw [matrix_identity]
  have hd : 200*(475+130*Z) ≤ diag8 Z (1+2*x) := by
    unfold diag8
    linarith only [hz, hx, mul_nonneg hz hx, mul_nonneg hz (sq_nonneg x)]
  have hb : 0 ≤ 22360-17766*Z := by linarith only [hz1]
  have hc : 22360-17766*Z ≤ 200*(112-89*Z) := by linarith only [hz1]
  have hcross := mul_le_mul_of_nonneg_left (neg_abs_le (2*x-1)) hb
  have hcross' := mul_le_mul_of_nonneg_right hc (abs_nonneg (2*x-1))
  unfold matrixForm
  rw [neg_sq, sq_abs]
  linarith only [hz1, hcross, hcross', mul_le_mul_of_nonneg_right hd (sq_nonneg (2*x-1))]

theorem joint8 {x Z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ Z) (hz1 : Z ≤ 1) :
    25/2304 ≤ U x + Z*W x := by
  linarith only [matrix_comparison hx hz hz1, matrix_lower hz hz1 1 (-|2*x-1|)]

theorem W_counterexample : W (1/2) = -5404/2304 := by
  norm_num [W, H4]

/-- 第 8.3 节的最后三个二次式，不需要 p 的先验上界。 -/
theorem long8_last {h y p T u v d₀ d₁ d₂ : ℝ}
    (hh : 0 ≤ h) (hy : 0 ≤ y) (hs : h+y=1)
    (hid : T-31*u^2-12*v^2 = h^2*d₀+2*h*y*d₁+y^2*d₂)
    (h0 : 13-96*p+186*p^2 ≤ d₀) (h1 : 25-242*p+595*p^2 ≤ d₁)
    (h2 : 235-2368*p+6000*p^2 ≤ d₂) :
    31*u^2+12*v^2 < T := by
  have a : 1/2 ≤ d₀ := by linarith only [h0, sq_nonneg (186*p-48)]
  have b : 1/4 ≤ d₁ := by linarith only [h1, sq_nonneg (595*p-121)]
  have c : 1/2 ≤ d₂ := by linarith only [h2, sq_nonneg (6000*p-1184)]
  have hid' : (h+y)^2=1 := by rw [hs]; norm_num
  linarith only [hid, hid', mul_le_mul_of_nonneg_left a (sq_nonneg h),
    mul_le_mul_of_nonneg_left b (mul_nonneg hh hy),
    mul_le_mul_of_nonneg_left c (sq_nonneg y), sq_nonneg h, sq_nonneg y]

/-! ## 第 3 节。真的在乘积测度上交换两个端点。 -/

section Pairs
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

/-- 在相同的两个测度之间交换积分变量。 -/
private theorem sum_swap {f : S × S → ℝ} (hf : Integrable f (μ.prod μ)) :
    (∫ x, (f x + f x.swap) ∂μ.prod μ) = 2 * ∫ x, f x ∂μ.prod μ := by
  have hs : Integrable (fun x : S × S => f x.swap) (μ.prod μ) := hf.swap
  rw [integral_add hf hs, integral_prod_swap, two_mul]

/-- F=E/t^m，Q=b w(a)/t^m，B=(t-b)^2/t^m。
    一切逐点不等式只在几乎处处要求，允许对角线和割迹上有例外。 -/
theorem pair_integral {F Q B : S × S → ℝ} {d : ℝ}
    (hf : Integrable F (μ.prod μ)) (hq : Integrable Q (μ.prod μ))
    (hb : Integrable B (μ.prod μ))
    (hp : ∀ᵐ x ∂μ.prod μ, F x + F x.swap + d*(B x + B x.swap) ≤ Q x + Q x.swap) :
    (∫ x, F x ∂μ.prod μ) + d*(∫ x, B x ∂μ.prod μ) ≤ ∫ x, Q x ∂μ.prod μ := by
  have hf' : Integrable (fun x : S × S => F x + F x.swap) (μ.prod μ) := hf.add hf.swap
  have hq' : Integrable (fun x : S × S => Q x + Q x.swap) (μ.prod μ) := hq.add hq.swap
  have hb' : Integrable (fun x : S × S => B x + B x.swap) (μ.prod μ) := hb.add hb.swap
  have h := integral_mono_ae (hf'.add (hb'.const_mul d)) hq' hp
  simp only [Pi.add_apply] at h
  rw [integral_add hf' (hb'.const_mul d), integral_const_mul, sum_swap hf, sum_swap hb,
    sum_swap hq] at h
  linarith only [h]

/-- 从未除分母的双点比较归约为面积差。ρ(x)=t(x)^m，A=μ.real univ。
    F,Q,B 已除去 ρ。C 是曲率积分乘 c_n。 -/
theorem pair_area {F Q B ρ : S × S → ℝ} {A C d ω : ℝ}
    (hA : A = μ.real univ) (hpos : 0 < A)
    (hf : Integrable F (μ.prod μ)) (hq : Integrable Q (μ.prod μ))
    (hb : Integrable B (μ.prod μ))
    (divGeom : A^2 + A*C ≤ ∫ x, F x ∂μ.prod μ)
    (polarGeom : (∫ x, Q x ∂μ.prod μ) ≤ A*ω)
    (point : ∀ᵐ x ∂μ.prod μ, 0 < ρ x ∧
      ρ x * (F x + F x.swap + d*(B x + B x.swap)) ≤ ρ x * (Q x + Q x.swap)) :
    C + d*((∫ x, B x ∂μ.prod μ)/A) ≤ ω - μ.real univ := by
  have h := pair_integral (d := d) hf hq hb (by
    filter_upwards [point] with x hx
    exact le_of_mul_le_mul_left hx.2 hx.1)
  rw [← hA, ← mul_le_mul_iff_right₀ hpos]
  have hdiv : A*(d*((∫ x, B x ∂μ.prod μ)/A)) = d*(∫ x, B x ∂μ.prod μ) := by
    field_simp
  rw [mul_add, hdiv]
  linarith only [h, divGeom, polarGeom]

/-- 第 35 讲与式 (3.1)–(3.3)。x 表示有序点对，x.swap 表示反向。
    t 是半弦长，b 是终端余弦，e 是未除 t^m 的单端量。 -/
theorem chord_area {t b e : S × S → ℝ} {w : ℝ → ℝ} {m : ℕ} {C d ω : ℝ}
    (hA : 0 < μ.real univ)
    (hf : Integrable (fun x => e x / t x ^ m) (μ.prod μ))
    (hq : Integrable (fun x => b x * w (b x.swap) / t x ^ m) (μ.prod μ))
    (hb : Integrable (defect m t b) (μ.prod μ))
    (divGeom : (μ.real univ)^2 + μ.real univ*C ≤ ∫ x, e x / t x ^ m ∂μ.prod μ)
    (polarGeom : (∫ x, b x * w (b x.swap) / t x ^ m ∂μ.prod μ) ≤ μ.real univ * ω)
    (regular : ∀ᵐ x ∂μ.prod μ, 0 < t x ∧ t x.swap = t x)
    (point : ∀ᵐ x ∂μ.prod μ,
      e x.swap + e x + d*((t x-b x.swap)^2+(t x-b x)^2) ≤
        b x*w (b x.swap) + b x.swap*w (b x)) :
    C + d*((∫ x, (t x-b x)^2 / t x ^ m ∂μ.prod μ)/μ.real univ) ≤ ω - μ.real univ := by
  apply pair_area (ρ := fun x => t x ^ m) rfl hA hf hq hb divGeom polarGeom
  filter_upwards [regular, point] with x hx h
  refine ⟨pow_pos hx.1 m, ?_⟩
  simp only [defect, hx.2, Prod.swap_swap]
  have hpos := (pow_pos hx.1 m).le
  apply mul_le_mul_of_nonneg_left _ hpos
  convert div_le_div_of_nonneg_right h hpos using 1 <;> ring

end Pairs

end BoundaryArea
