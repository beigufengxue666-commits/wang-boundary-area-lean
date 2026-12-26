import BoundaryArea
import BoundaryArea.Jacobi

/-! # 角权的二阶余项。沿 [0,1] 上的线段两次使用微分比较。 -/
noncomputable section
open Set Filter Topology
namespace BoundaryArea.Odd
abbrev I := Icc (0 : ℝ) 1
def First (f p : ℝ → ℝ) : Prop := ∀ s ∈ I, HasDerivAt f (p s) s
structure Twice (f p q : ℝ → ℝ) : Prop where
  d : First f p
  dd : First p q

variable {f g p q r k : ℝ → ℝ} {a b t z c : ℝ}

lemma First.compare (hf : First f p) (hg : First g q) (h : ∀ s ∈ I, p s ≤ q s)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) : f b - f a ≤ g b - g a := by
  have H : AntitoneOn (fun x => f x - g x) I := by
    apply Radial.anti_segment
    · exact fun s hs => ((hf s hs).sub (hg s hs)).continuousAt
    · intro s hs
      have hi := Ioo_subset_Icc_self hs
      exact ⟨_, (hf s hi).sub (hg s hi), sub_nonpos.mpr (h s hi)⟩
  have hh : f b - g b ≤ f a - g a := H ha hb hab
  linarith only [hh]

lemma First.angle (hf : First f p) (hp : ∀ x ∈ I, p x ≤ c) (ha : a ∈ I) (hb : b ∈ I) :
    (a-b)*(f a - f b) ≤ c*(a-b)^2 := by
  have hl : First (fun x => c*x) (fun _ => c) := by
    intro s _
    simpa using (hasDerivAt_id' s).const_mul c
  rcases le_total a b with h | h
  · have e := hf.compare hl hp ha hb h
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h)]
  · have e := hf.compare hl hp hb ha h
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h)]

lemma Twice.compare (hf : Twice f p q) (hg : Twice g r k)
    (h₀ : f 0 = g 0) (h₁ : p 0 = r 0) (h : ∀ x ∈ I, q x ≤ k x) :
    f 1 ≤ g 1 := by
  have h0 : 0 ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : 1 ∈ I := ⟨zero_le_one, le_rfl⟩
  have hd : ∀ x ∈ I, p x ≤ r x := by
    intro x hx
    have hh := hf.dd.compare hg.dd h h0 hx hx.1
    rwa [h₁, sub_le_sub_iff_right] at hh
  have hh := hf.d.compare hg.d hd h0 h1 zero_le_one
  rwa [h₀, sub_le_sub_iff_right] at hh

def path (t z u : ℝ) := t + (z-t)*u

lemma path_mem (ht : t ∈ I) (hz : z ∈ I) {u : ℝ} (hu : u ∈ I) : path t z u ∈ I := by
  unfold path
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hu.2), mul_nonneg hz.1 hu.1]
  · linarith only [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_right hz.2 hu.1]

lemma path_le {u : ℝ} (hu : u ∈ I) (h : t ≤ a) (h' : z ≤ b) : path t z u ≤ path a b u := by
  unfold path
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_right h' hu.1]

def rem (f p q : ℝ → ℝ) (t z u : ℝ) := if z = t then q t/2 * u^2 else
    (f (path t z u) - f t - p t * ((z-t)*u)) / (z-t)^2

def vel (p q : ℝ → ℝ) (t z u : ℝ) := if z = t then q t*u else
    (p (path t z u) - p t) / (z-t)

def W (f p q : ℝ → ℝ) (t z : ℝ) := rem f p q t z 1

lemma rem_zero : rem f p q t z 0 = 0 := by simp [rem, path]
lemma vel_zero : vel p q t z 0 = 0 := by simp [vel, path]

lemma taylor (f p q : ℝ → ℝ) (t z : ℝ) :
    f z = f t + p t * (z-t) + W f p q t z * (z-t)^2 := by
  by_cases h : z = t
  · simp [h]
  · have hp : path t z 1 = z := by unfold path; ring
    rw [W, rem, if_neg h, hp, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr h))]
    ring

lemma quad_twice (c : ℝ) :
    Twice (fun u => c/2*u^2) (fun u => c*u) (fun _ => c) := by
  constructor
  · intro s _
    exact (((hasDerivAt_id' s).fun_pow 2).const_mul (c/2)).congr_deriv (by norm_num; ring)
  · intro s _
    simpa using (hasDerivAt_id' s).const_mul c

lemma Twice.rem (hf : Twice f p q) (ht : t ∈ I) (hz : z ∈ I) :
    Twice (Odd.rem f p q t z) (vel p q t z) (fun u => q (path t z u)) := by
  unfold Odd.rem vel
  by_cases h : z = t
  · subst z
    simpa only [if_true, path, sub_self, zero_mul, add_zero] using quad_twice (q t)
  have hn := sub_ne_zero.mpr h
  have hp (u : ℝ) : HasDerivAt (path t z) (z-t) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (z-t)).const_add t
  simp only [if_neg h]
  constructor
  · intro s hs
    have h1 := (hf.d _ (path_mem ht hz hs)).comp s (hp s)
    have h2 := ((hasDerivAt_id' s).const_mul (z-t)).const_mul (p t)
    refine (((h1.sub_const (f t)).sub h2).div_const ((z-t)^2)).congr_deriv ?_
    field_simp
  · intro s hs
    have h1 := (hf.dd _ (path_mem ht hz hs)).comp s (hp s)
    exact ((h1.sub_const (p t)).div_const (z-t)).congr_deriv (by field_simp)

lemma Twice.W_lower (hf : Twice f p q) (ht : t ∈ I) (hz : z ∈ I)
    (hc : ∀ u ∈ I, c ≤ q u) : c/2 ≤ W f p q t z := by
  have h := (quad_twice c).compare (hf.rem ht hz)
    (by simp [rem_zero]) (by simp [vel_zero]) (fun _ hu => hc _ (path_mem ht hz hu))
  simpa only [one_pow, mul_one] using h

lemma Twice.W_anti (hf : Twice f p q) (hq : AntitoneOn q I) (ht : t ∈ I) (hz : z ∈ I)
    (ha : a ∈ I) (hb : b ∈ I) (ht' : t ≤ a) (hz' : z ≤ b) :
    W f p q a b ≤ W f p q t z := by
  exact (hf.rem ha hb).compare (hf.rem ht hz)
    (by rw [rem_zero, rem_zero]) (by rw [vel_zero, vel_zero])
    (fun _ hu => hq (path_mem ht hz hu) (path_mem ha hb hu) (path_le hu ht' hz'))

lemma Twice.slope_lower (hf : Twice f p q) (ht : t ∈ I) (hp : p 0 = 0)
    (hc : ∀ u ∈ I, c ≤ q u) : c*t ≤ p t := by
  have hl : First (fun u => c*u) (fun _ => c) := (quad_twice c).dd
  have h := hl.compare hf.dd hc ⟨le_rfl, zero_le_one⟩ ht ht.1
  simpa only [hp, mul_zero, sub_zero] using h

end BoundaryArea.Odd
