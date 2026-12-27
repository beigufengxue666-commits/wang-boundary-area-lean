import BoundaryArea.Profile
import BoundaryArea.Angle7
import BoundaryArea.SevenJ

/-!
# 五、七维的端点比较
把径向方程和剩余的单变量级数估计明确分开。无需假定短弦不等式或任意双点比较。
-/
noncomputable section
open Set Filter
namespace BoundaryArea.Odd

structure Five (G P Q g : ℝ → ℝ) : Prop extends Profile 4 G P Q g where
  lo : 43243/100000 ≤ G 1
  hi : G 1 ≤ 43275/100000
  low : ∀ t ∈ I, 21/100 ≤ G t
  high : ∀ t ∈ I, P t ≤ 271/1000
  slope : ∀ t ∈ I, wp 4 G P t ≤ 3/100
  curv : ∀ t ∈ I, -(54/1000) ≤ wpp 4 G P Q t

structure Seven (G P Q g : ℝ → ℝ) : Prop extends Profile 6 G P Q g where
  lo : 327400/1000000 ≤ G 1
  hi : G 1 ≤ 327405/1000000
  low : ∀ t ∈ I, 616/10000 ≤ G t
  upper : ∀ t ∈ I, wp 6 G P t ≤ envelope (1-t)
  anti : AntitoneOn (wpp 6 G P Q) I
  right : -(14/100) ≤ wpp 6 G P Q 1
  trunc : ∀ t ∈ I, 0 ≤ G t - cubic (G 1) t ∧ G t - cubic (G 1) t ≤ (1-t)^4/90

variable {G P Q g : ℝ → ℝ} {m : ℕ} {a b t z : ℝ}

lemma Profile.zero (f : Profile m G P Q g) : wp m G P 0 = 0 := by
  unfold wp
  rw [f.ends.1]
  rcases f.dim with rfl | rfl <;> norm_num

lemma Profile.radial_lower (f : Profile m G P Q g) {c : ℝ} (hc : 0 < c)
    (hs : ∀ s ∈ I, c ≤ G s) (ha : c ≤ A m (G 1)) (hb : 0 ≤ B m (G 1))
    (ht : 0 < t) : c ≤ g t := by
  rcases le_total t 1 with h|h
  · have hp : t^(m-3) ≤ 1 := pow_le_one₀ ht.le h
    have hg := (hs t ⟨ht.le, h⟩).trans_eq (f.radial t ⟨ht,h⟩).1
    have hgp : 0 ≤ g t := nonneg_of_mul_nonneg_right (hc.le.trans hg) (pow_pos ht _)
    exact hg.trans (mul_le_of_le_one_left hgp hp)
  · have hy : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt h
    have he := (f.extension _ hy).1
    rw [Real.sq_sqrt ht.le] at he
    rw [he]
    exact le_add_of_le_of_nonneg ha (by positivity)

theorem Five.lower (f : Five G P Q g) (ht : 0 < t) : 21/100 ≤ g t :=
  f.toProfile.radial_lower (by norm_num) f.low (by unfold A B; norm_num; linarith [f.hi])
    (by unfold B; norm_num; linarith [f.lo]) ht

theorem Seven.lower (f : Seven G P Q g) (ht : 0 < t) : 616/10000 ≤ g t :=
  f.toProfile.radial_lower (by norm_num) f.low (by unfold A B; norm_num; linarith [f.hi])
    (by unfold B; norm_num; linarith [f.lo]) ht

theorem Five.short (f : Five G P Q g) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    E 4 g t z + 39/500*(t-z)^2 ≤ z*weight 4 G P z := by
  have ht' := Ioc_subset_Icc_self ht
  have hz' := Ioc_subset_Icc_self hz
  have h := f.toProfile.twice
  have hn := h.W_lower ht' hz' f.curv
  apply endpoint_of_L f.toProfile ht hz.1
  exact short5 ht.1 hz.1 hz.2 (f.low _ ht') (f.high _ ht')
    (h.slope_lower ht' f.toProfile.zero f.curv) (by linarith only [hn])

set_option maxHeartbeats 1200000 in
lemma Seven.one (f : Seven G P Q g) (ht : t ∈ Ioc (0 : ℝ) 1) :
    7/10000 ≤ L 6 G P Q t 1 := by
  rcases ht.2.eq_or_lt with he | he
  · subst t
    have hp := f.toProfile.ends.2
    have hq := f.right
    unfold L W rem
    rw [if_pos rfl]
    unfold wp
    norm_num
    linarith only [hp, hq, f.lo]
  · have hid := angular_identity f.toProfile ht (z := 1) zero_lt_one
    have hg := (f.radial t ht).1
    have hh : E 6 g t 1 = t^6 - 3*t^2*(2*t-1)*G t := by
      rw [hg]
      unfold E D
      have ht' := ht.1
      norm_num
      field_simp
      ring
    have hw : weight 6 G P 1 = 1-3*G 1 := by norm_num [weight]
    rw [hh, hw] at hid
    have hr := f.trunc t (Ioc_subset_Icc_self ht)
    have h := cubic_bound f.lo f.hi ht.1.le ht.2 hr.1 hr.2
    apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr he) 2)
    linarith only [hid, h]

theorem Seven.short (f : Seven G P Q g) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    E 6 g t z + (7/10000 + (if z ≤ 3/5 then 17/2500 else 0))*(t-z)^2 ≤
      z*weight 6 G P z := by
  have ht' := Ioc_subset_Icc_self ht
  have hz' := Ioc_subset_Icc_self hz
  have h := f.toProfile.twice
  have h₀ : 0 ∈ I := ⟨le_rfl,zero_le_one⟩
  have h₁ : 1 ∈ I := ⟨zero_le_one,le_rfl⟩
  have hw := h.W_anti f.anti ht' hz' ht' h₁ le_rfl hz.2
  have he := h.W_anti f.anti h₀ h₁ ht' h₁ ht.1.le le_rfl
  have hx : W (weight 6 G P) (wp 6 G P) (wpp 6 G P Q) 0 1 ≤ -(13/1000) := by
    unfold W rem
    rw [f.toProfile.zero]
    norm_num [path,weight]
    linarith only [f.lo, f.low 0 h₀]
  have hw' : wp 6 G P t ≤ 34/10000 :=
    (f.upper t ht').trans (envelope_max _ (sub_nonneg.mpr ht.2))
  have hG : 0 ≤ G t := le_trans (by norm_num) (f.low _ ht')
  have hh := short7 ht.1 hz.1 hz.2 hG hw' hw (he.trans hx) (f.one ht)
  apply endpoint_of_L f.toProfile ht hz.1
  refine le_trans hh (le_of_eq ?_)
  unfold L
  ring

theorem Five.pair (f : Five G P Q g) (ht : 0 < t)
    (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    E 4 g t a + E 4 g t b + 9/725*((t-a)^2+(t-b)^2) ≤
      b*weight 4 G P a + a*weight 4 G P b := by
  let r := min t 1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min ht zero_lt_one, min_le_right _ _⟩
  have he {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
      E 4 g t z + 1/25*(t-r)^2 ≤ E 4 g r z := by
    rcases le_total t 1 with h|h
    · simp [r, min_eq_left h]
    · unfold r
      rw [min_eq_right h]
      exact long5 f.extension f.lo f.hi h hz.1 hz.2
  exact pair5 (f.short hr ha) (f.short hr hb) (he ha) (he hb)
    (f.toProfile.twice.d.angle f.slope (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb))

theorem Seven.pair (f : Seven G P Q g) (ht : 0 < t)
    (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    E 6 g t a + E 6 g t b + 7/10175*((t-a)^2+(t-b)^2) ≤
      b*weight 6 G P a + a*weight 6 G P b := by
  let r := min t 1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min ht zero_lt_one, min_le_right _ _⟩
  have he {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
      E 6 g t z + 1/25*(t-r)^2 ≤ E 6 g r z := by
    rcases le_total t 1 with h|h
    · simp [r, min_eq_left h]
    · unfold r
      rw [min_eq_right h]
      exact long7 f.extension f.lo f.hi h hz.1 hz.2
  have hs : ∀ x ∈ I, wp 6 G P x ≤ 17/5000 := by
    intro x hx
    have h := (f.upper _ hx).trans (envelope_max _ (sub_nonneg.mpr hx.2))
    linarith only [h]
  have h := f.toProfile.twice
  have ha' := Ioc_subset_Icc_self ha
  have hb' := Ioc_subset_Icc_self hb
  exact pair7 (f.short hr ha) (f.short hr hb) (he ha) (he hb)
    (h.d.angle hs ha' hb') (large_exchange h f.anti f.toProfile.zero f.upper ha' hb')

end BoundaryArea.Odd
