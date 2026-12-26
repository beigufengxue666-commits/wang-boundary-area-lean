import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/-!
# 区间上的整系数多项式证书
系数按次数从低到高存储。所有整数运算都由内核复核。
-/
namespace BoundaryArea.Cert
abbrev Poly := List ℤ

noncomputable def ev (x : ℝ) : Poly → ℝ
  | [] => 0
  | c::cs => c + x * ev x cs

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | c::p, d::q => (c+d)::plus p q

def scale (k : ℤ) (p : Poly) := p.map (k * ·)
def lin (a b : ℤ) (p : Poly) := plus (scale a p) (0::scale b p)

theorem ev_plus (x : ℝ) (p q : Poly) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons c p ih =>
    cases q with
    | nil => simp [ev,plus]
    | cons d q => simp only [ev,plus,ih,Int.cast_add]; ring

theorem ev_scale (x : ℝ) (k : ℤ) (p : Poly) : ev x (scale k p) = k * ev x p := by
  induction p with
  | nil => simp [ev,scale]
  | cons c p ih =>
    change ev x (k*c::scale k p) = _
    rw [ev,ev,ih,Int.cast_mul]
    ring

theorem ev_lin (x : ℝ) (a b : ℤ) (p : Poly) :
    ev x (lin a b p) = (a+b*x) * ev x p := by
  simp only [lin, ev_plus, ev, ev_scale, Int.cast_zero]
  ring

def factor (d : ℤ) : ℕ → Poly
  | 0 => [1]
  | n+1 => lin d d (factor d n)

theorem ev_factor (x : ℝ) (d : ℤ) (n : ℕ) :
    ev x (factor d n) = ((d : ℝ) + d*x)^n := by
  induction n with
  | zero => simp [factor, ev]
  | succ n ih => rw [factor, ev_lin, ih, pow_succ']

/-- 对 x=(a+bu)/(d+du) 清分母。n 是统一使用的幂，允许多项式次数较低。 -/
def change (a b d : ℤ) : ℕ → Poly → Poly
  | 0, _ => []
  | _+1, [] => []
  | n+1, c::p => plus (scale c (factor d (n+1))) (lin a b (change a b d n p))

theorem ev_change (a b d : ℤ) (x u : ℝ) (n : ℕ) (p : Poly) (hp : p.length ≤ n)
    (he : x * (d+d*u) = a+b*u) :
    ev u (change a b d n p) = (d+d*u)^n * ev x p := by
  induction n generalizing p with
  | zero =>
    have ht : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
    simp [ht, ev, change]
  | succ n ih =>
    cases p with
    | nil => simp [change, ev]
    | cons c p =>
      have hh : p.length ≤ n := Nat.le_of_succ_le_succ hp
      rw [change, ev_plus, ev_scale, ev_factor, ev_lin, ih p hh, ← he, ev, pow_succ]
      ring

def good (p : Poly) : Bool := p.all (fun k => decide (0 ≤ k))

theorem ev_nonneg {x : ℝ} (hx : 0 ≤ x) (p : Poly) (h : good p = true) : 0 ≤ ev x p := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    simp only [good, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg.mpr h.1) (mul_nonneg hx (ih h.2))

/-- 用略宽的右端点，闭区间的两个端点都不需要额外的连续性操作。 -/
theorem param {x : ℝ} {a b d : ℤ} (hd : 0 < d)
    (hl : (a : ℝ) ≤ d*x) (hr : (d : ℝ)*x < b) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 < (d : ℝ)+d*u ∧ x * (d+d*u) = a+b*u := by
  let u := (d*x-a)/(b-d*x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
  refine ⟨u, hu, by positivity, ?_⟩
  have he : u*(b-d*x) = d*x-a := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  linarith only [he]

end BoundaryArea.Cert
