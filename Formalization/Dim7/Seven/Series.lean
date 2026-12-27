import Seven.Setup
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! 七维角权与径向权的幂级数构造、端点导数及二阶差商比较。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def lo (j : ℝ) := (j+2)/(2*j+2)
def dn (j x : ℝ) := 3*j^2+17*j+24 - (j+1)*(2*j+6)*x
def frac (j x : ℝ) := (j^2+7*j+16)/dn j x

theorem lo_le {j : ℝ} (hj : 6 ≤ j) : lo j ≤ 3/5 := by
  unfold lo
  rw [div_le_iff₀ (by linarith : 0 < 2*j+2)]
  linarith

theorem dn_pos {j x : ℝ} (hj : 5 ≤ j) (hx : x ≤ 3/5) : 0 < dn j x := by
  unfold dn
  nlinarith [mul_nonneg (show 0 ≤ (j+1)*(2*j+6) by nlinarith)
    (sub_nonneg.mpr hx)]

theorem frac_mono {j x y : ℝ} (hj : 5 ≤ j) (h : x ≤ y) (hy : y ≤ 3/5) :
    frac j x ≤ frac j y := by
  apply div_le_div_of_nonneg_left (by nlinarith) (dn_pos hj hy)
  unfold dn
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by nlinarith)) _

theorem frac_lo {j : ℝ} (hj : 5 ≤ j) : lo j ≤ frac j (lo (j+1)) := by
  unfold frac
  rw [le_div_iff₀ (dn_pos hj (lo_le (by linarith)))]
  unfold lo dn
  field_simp
  nlinarith

theorem frac_hi {j : ℝ} (hj : 6 ≤ j) : frac j (3/5) ≤ 3/5 := by
  unfold frac
  rw [div_le_iff₀ (dn_pos (by linarith : 5 ≤ j) le_rfl)]
  unfold dn
  nlinarith

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem ratios_exist : ∃ r : ℕ → ℝ, ∀ i : ℕ, lo (i+6 : ℝ) ≤ r i ∧
    r i ≤ 3/5 ∧ r i = frac (i+6 : ℝ) (r (i+1)) := by
  letI : ∀ i : ℕ, Fact (lo (i+6 : ℝ) ≤ 3/5) := fun i =>
    ⟨lo_le (by simp)⟩
  let X := ∀ i : ℕ, Icc (lo (i+6 : ℝ)) (3/5)
  let T : X →o X := {
    toFun := fun r i => ⟨frac (i+6 : ℝ) (r (i+1)), by
      have h := (r (i+1)).property
      have hj : 6 ≤ (i+6 : ℝ) := by simp
      constructor
      · refine (frac_lo (by linarith : 5 ≤ (i+6 : ℝ))).trans
          (frac_mono (by linarith) ?_ h.2)
        convert h.1 using 2
        push_cast
        ring
      · exact (frac_mono (by linarith) h.2 le_rfl).trans (frac_hi hj)⟩
    monotone' := by
      intro r q h i
      exact frac_mono (by linarith [(Nat.cast_nonneg (α := ℝ) i)] : 5 ≤ (i+6 : ℝ)) (h (i+1)) (q (i+1)).property.2 }
  exact ⟨fun i => (T.lfp i).val, fun i => ⟨(T.lfp i).property.1, (T.lfp i).property.2,
    congrArg Subtype.val (congrFun (T.map_lfp.symm) i)⟩⟩

def R : ℕ → ℝ := fun j => if j = 5 then frac 5 (ratios_exist.choose 0)
  else ratios_exist.choose (j-6)

theorem R_spec {j : ℕ} (hj : 6 ≤ j) :
    lo j ≤ R j ∧ R j ≤ 3/5 ∧ R j = frac j (R (j+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := ratios_exist.choose_spec i
  simp only [R, if_neg (show 6+i ≠ 5 by omega), if_neg (show 6+i+1 ≠ 5 by omega),
    show 6+i-6 = i by omega, show 6+i+1-6 = i+1 by omega, Nat.cast_add, Nat.cast_ofNat]
  rwa [add_comm (6:ℝ)]

theorem R5 : R 5 = frac 5 (R 6) := by norm_num [R]

theorem R5_bounds : 7/12 ≤ R 5 ∧ R 5 ≤ 61/100 := by
  have h := R_spec (j:=6) le_rfl
  rw [R5]
  constructor
  · refine le_trans ?_ (frac_mono le_rfl h.1 h.2.1)
    norm_num [frac, dn, lo]
  · refine le_trans (frac_mono le_rfl h.2.1 le_rfl) ?_
    norm_num [frac, dn]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem R_bounds {j : ℕ} (hj : 5 ≤ j) : 1/2 ≤ R j ∧ R j ≤ 61/100 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    exact ⟨by linarith [R5_bounds.1], R5_bounds.2⟩
  have H := R_spec h
  refine ⟨le_trans ?_ H.1, by linarith [H.2.1]⟩
  unfold lo
  rw [le_div_iff₀ (by positivity)]
  linarith

def v : ℝ := (5722-3899*R 5)/(17480-11914*R 5)

theorem vb : 0.327400 ≤ v ∧ v ≤ 0.327405 := by
  have H := R5_bounds
  unfold v
  have hp : 0 < 17480-11914*R 5 := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def a : ℕ → ℝ
  | 0 => v
  | 1 => 4*v-2
  | 2 => (19*v-5)/2
  | 3 => (529*v-179)/30
  | 4 => (1702*v-557)/60
  | j+5 => R (j+5) * a (j+4)

theorem a5 : a 5 = (8740*v-2861)/210 := by
  rw [a, a]
  have hp : 0 < 17480-11914*R 5 := by linarith [R5_bounds]
  have hv : v = (5722-3899*R 5)/(17480-11914*R 5) := rfl
  change R 5 * _ = _
  rw [eq_div_iff hp.ne'] at hv
  linarith

theorem apos (j : ℕ) : 0 < a (j+4) := by
  induction j with
  | zero => norm_num [a]; linarith [vb]
  | succ j ih =>
    rw [show j+1+4 = j+5 by omega, a]
    exact mul_pos (by linarith [(R_bounds (j:=j+5) (by omega)).1]) ih

theorem arat {j : ℕ} (hj : 5 ≤ j) : a j = R j * a (j-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem rec_a {j : ℕ} (hj : 5 ≤ j) :
    (j+1:ℝ)*(2*j+6)*a (j+1) = (3*(j:ℝ)^2+17*j+24)*a j -
      ((j:ℝ)^2+7*j+16)*a (j-1) := by
  have he : R j = frac j (R (j+1)) := by
    rcases hj.eq_or_lt with h|h
    · subst j; norm_num; exact R5
    exact (R_spec h).2.2
  have hd := dn_pos (show 5 ≤ (j:ℝ) by exact_mod_cast hj)
    (R_spec (j:=j+1) (by omega)).2.1
  rw [frac, eq_div_iff hd.ne'] at he
  unfold dn at he
  rw [arat (j:=j+1) (by omega), Nat.add_sub_cancel, arat hj]
  linear_combination -a (j-1) * he

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def Rad (c : ℕ → ℝ) : Prop := ∀ k : ℕ,
  Summable (fun n : ℕ => (n:ℝ)^k * (|c n| * (3/2:ℝ)^n))

def der (c : ℕ → ℝ) (n : ℕ) := (n+1:ℝ)*c (n+1)
def ser (c : ℕ → ℝ) (s : ℝ) := ∑' n : ℕ, c n * s^n

variable {c : ℕ → ℝ} {s : ℝ}

theorem Rad.der (hc : Rad c) : Rad (Odd.der c) := by
  intro k
  have h := (summable_nat_add_iff 1).mpr (hc (k+1))
  refine h.of_norm_bounded ?_
  intro i
  simp only [Real.norm_eq_abs, Odd.der, abs_mul, abs_pow, abs_abs, Nat.cast_add,
    Nat.cast_one, abs_of_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℝ)),
    abs_of_pos (show (0:ℝ)<3/2 by norm_num), abs_of_pos (show 0<(i:ℝ)+1 by positivity)]
  rw [pow_succ, pow_succ]
  have h₁ : (i:ℝ)^k ≤ (i+1:ℝ)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  nlinarith only [mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ ((i:ℝ)+1)*|c (i+1)| *(3/2:ℝ)^i by positivity),
    show 0 ≤ (i+1:ℝ)^k*((i:ℝ)+1)*|c (i+1)| *(3/2:ℝ)^i by positivity]

theorem Rad.norm (hc : Rad c) : Summable (fun i => |c i| *(3/2:ℝ)^i) := by
  simpa using hc 0

theorem Rad.summable (hc : Rad c) (hs : |s| ≤ 3/2) :
    Summable (fun i : ℕ => c i * s^i) := by
  refine hc.norm.of_norm_bounded (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs _) (abs_nonneg _)

theorem Rad.sum (hc : Rad c) (hs : |s| ≤ 3/2) :
    HasSum (fun i : ℕ => c i * s^i) (ser c s) := (hc.summable hs).hasSum


end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem Rad.diff (hc : Rad c) (hs : |s| < 3/2) :
    HasDerivAt (ser c) (ser (Odd.der c) s) s := by
  let g := fun (i : ℕ) (x : ℝ) => c i * x^i
  let g' := fun (i : ℕ) (x : ℝ) => c i * ((i:ℝ)*x^(i-1))
  let u := fun (i : ℕ) => (i:ℝ)^1 * (|c i| * (3/2:ℝ)^i)
  have m : s ∈ Ioo (-(3/2:ℝ)) (3/2) := abs_lt.mp hs
  have h := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=g')
    (show Summable u from hc 1) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => (hasDerivAt_pow i y).const_mul (c i)) (by
      intro i y hy
      dsimp [g',u]
      rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),
        pow_one, mul_left_comm |c i|]
      have he : |y|^(i-1) ≤ (3/2:ℝ)^i :=
        (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      gcongr) m (hc.summable hs.le) m
  have ht : HasSum (fun i => g' i s) (ser (Odd.der c) s) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g', Odd.der, mul_left_comm, mul_assoc] using hc.der.sum hs.le
  rw [ht.tsum_eq] at h
  exact h

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem rad_a : Rad a := by
  have h : ∀ i : ℕ, |a i| ≤ 2*(61/100:ℝ)^i := by
    intro i
    induction i with
    | zero =>
      rw [abs_le]
      norm_num [a]
      constructor <;> linarith [vb]
    | succ i ih =>
      by_cases hi : i < 4
      · interval_cases i <;> rw [abs_le] <;> norm_num [a] <;> constructor <;> linarith [vb]
      have hr := R_bounds (j:=i+1) (by omega)
      rw [arat (by omega : 5 ≤ i+1), abs_mul, Nat.add_sub_cancel,
        abs_of_pos (by linarith : 0 < R (i+1)), pow_succ, ← mul_assoc, mul_comm (R (i+1))]
      exact mul_le_mul ih hr.2 (by linarith) (by positivity)
  intro k
  have hh := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(61/100:ℝ)*(3/2)‖ < 1 by norm_num)).mul_left (2:ℝ)
  refine hh.of_norm_bounded (fun i => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h i) (by positivity : 0 ≤ (3/2:ℝ)^i)) (by positivity : 0 ≤ (i:ℝ)^k)
  linarith only [he]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def back (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => c n

def Gen (s : ℝ) (c : ℕ → ℝ) (x : ℝ) := HasSum (fun n => c n * s^n) x
variable {x y : ℝ} {d : ℕ → ℝ}

theorem Gen.back (h : Gen s c x) : Gen s (Odd.back c) (s*x) := by
  unfold Gen at *
  rw [← hasSum_nat_add_iff' 1]
  simpa [Odd.back, pow_succ, mul_comm, mul_assoc, mul_left_comm] using h.mul_left s

theorem Gen.add (h : Gen s c x) (hd : Gen s d y) : Gen s (fun n => c n + d n) (x+y) := by
  simpa only [Gen,add_mul] using HasSum.add h hd

theorem Gen.sub (h : Gen s c x) (hd : Gen s d y) : Gen s (fun n => c n - d n) (x-y) := by
  simpa only [Gen,sub_mul] using HasSum.sub h hd

theorem Gen.mul (r : ℝ) (h : Gen s c x) : Gen s (fun n => r * c n) (r*x) := by
  simpa only [Gen,mul_assoc] using HasSum.mul_left r h

theorem Gen.eq (h : Gen s c x) (hd : Gen s d y) (he : ∀ n, c n = d n) : x = y := by
  rw [funext he] at h
  exact HasSum.unique h hd

theorem Gen.ofRad (hc : Rad c) (hs : |s| ≤ 3/2) : Gen s c (ser c s) := hc.sum hs

def oneSeq (n : ℕ) : ℝ := if n = 0 then 1 else 0
theorem gen_one (s : ℝ) : Gen s oneSeq 1 := by
  unfold Gen
  convert hasSum_ite_eq (0:ℕ) (1:ℝ) using 1
  ext n
  by_cases hn : n = 0 <;> simp [oneSeq,hn]

def delta (c : ℕ → ℝ) (j : ℕ) := c j - back c j
theorem Gen.delta (h : Gen s c x) : Gen s (Odd.delta c) ((1-s)*x) := by
  rw [sub_mul,one_mul]
  exact h.sub h.back

def bin := delta (delta (delta (delta oneSeq)))
theorem gen_bin (s : ℝ) : Gen s bin ((1-s)^4) := by
  convert (gen_one s).delta.delta.delta.delta using 1
  ring

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem bin_zero (j : ℕ) : bin (j+5) = 0 := by
  simp [bin,delta,back,oneSeq]

theorem ode_coeff (j : ℕ) :
    2 * back (der (der a)) j - 3 * back (back (der (der a))) j +
        back (back (back (der (der a)))) j +
      (6 * der a j - 20 * back (der a) j + 10 * back (back (der a)) j) -
      24 * delta a j = -12 * bin j := by
  by_cases hj : j < 5
  · interval_cases j <;>
      norm_num [der, delta, bin, back, oneSeq, a5, a.eq_5, a.eq_4, a.eq_3, a.eq_2, a.eq_1] <;> ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hj)
  have h := rec_a (j:=i+5) (by omega)
  rw [bin_zero]
  simp only [der, back, delta, Nat.succ_sub_one] at *
  push_cast at *
  linear_combination h

theorem ode_s (hs : |s| ≤ 3/2) :
    (2*s-3*s^2+s^3)*ser (der (der a)) s +
      (6-20*s+10*s^2)*ser (der a) s - 24*(1-s)*ser a s = -12*(1-s)^4 := by
  have C := Gen.ofRad rad_a hs
  have D := Gen.ofRad rad_a.der hs
  have E := Gen.ofRad rad_a.der.der hs
  have H := ((((E.back.mul 2).sub (E.back.back.mul 3)).add E.back.back.back).add
    (((D.mul 6).sub (D.back.mul 20)).add (D.back.back.mul 10))).sub (C.delta.mul 24)
  linear_combination H.eq ((gen_bin s).mul (-12)) ode_coeff

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def G (t : ℝ) := ser a (1-t)
def G1 (t : ℝ) := -ser (der a) (1-t)
def G2 (t : ℝ) := ser (der (der a)) (1-t)
def G3 (t : ℝ) := -ser (der (der (der a))) (1-t)
def G4 (t : ℝ) := ser (der (der (der (der a)))) (1-t)

def Dom (t : ℝ) := |1-t| < 3/2
variable {t : ℝ}

theorem dom (ht : t ∈ Icc (0:ℝ) 1) : Dom t := by
  unfold Dom
  rw [abs_lt]
  constructor <;> linarith [ht.1,ht.2]

theorem Dom.event (h : Dom t) : ∀ᶠ u in 𝓝 t, Dom u :=
  (show Continuous (fun u : ℝ => |1-u|) by fun_prop).continuousAt.eventually
    (gt_mem_nhds h)

theorem Dom.d0 (h : Dom t) : HasDerivAt G (G1 t) t := by
  simpa [Function.comp_def, G, G1] using
    (rad_a.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))

theorem Dom.d1 (h : Dom t) : HasDerivAt G1 (G2 t) t := by
  simpa [Function.comp_def, G1, G2] using
    ((rad_a.der.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))).neg

theorem Dom.d2 (h : Dom t) : HasDerivAt G2 (G3 t) t := by
  simpa [Function.comp_def, G2, G3] using
    (rad_a.der.der.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))

theorem Dom.d3 (h : Dom t) : HasDerivAt G3 (G4 t) t := by
  simpa [Function.comp_def, G3, G4] using
    ((rad_a.der.der.der.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))).neg

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem Dom.ode (h : Dom t) :
    t*(1-t^2)*G2 t + (4-10*t^2)*G1 t - 24*t*G t = -12*t^4 := by
  unfold G G1 G2
  linear_combination ode_s (show |1-t| ≤ 3/2 from le_of_lt h)

theorem Dom.ode1 (h : Dom t) :
    t*(1-t^2)*G3 t + (5-13*t^2)*G2 t - 44*t*G1 t - 24*G t = -48*t^3 := by
  have I := hasDerivAt_id' t
  have H := (((I.mul ((I.pow 2).const_sub 1)).mul h.d2).add
    ((((I.pow 2).const_mul 10).const_sub 4).mul h.d1)).sub
      ((I.const_mul 24).mul h.d0)
  have hh := ((I.pow 4).const_mul (-12)).congr_of_eventuallyEq (h.event.mono
    (fun u hu => hu.ode))
  have e := H.unique hh
  norm_num at e
  linear_combination e

theorem dom_zero : Dom 0 := by norm_num [Dom]
theorem dom_one : Dom 1 := by norm_num [Dom]

theorem G1_zero : G1 0 = 0 := by
  linarith [dom_zero.ode]

theorem G3_zero : G3 0 = 0 := by
  have I := hasDerivAt_id' (0:ℝ)
  have H := ((((I.mul ((I.pow 2).const_sub 1)).mul dom_zero.d3).add
    ((((I.pow 2).const_mul 13).const_sub 5).mul dom_zero.d2)).sub
      ((I.const_mul 44).mul dom_zero.d1)).sub (dom_zero.d0.const_mul 24)
  have hh := ((I.pow 3).const_mul (-48)).congr_of_eventuallyEq (dom_zero.event.mono
    (fun u hu => hu.ode1))
  have e := H.unique hh
  norm_num [G1_zero] at e
  linarith

theorem ser_zero (c : ℕ → ℝ) : ser c 0 = c 0 := by
  unfold ser
  rw [tsum_eq_single 0]
  · simp
  · intro i hi; simp [zero_pow hi]

theorem G_one : G 1 = v := by rw [G, sub_self, ser_zero, a]
theorem G1_one : G1 1 = 2-4*v := by
  rw [G1, sub_self, ser_zero]
  norm_num [der, a]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def b (j : ℕ) := 5*delta a j + der a j - bin j

theorem b_init : b 0 ≤ -0.05335 ∧ b 1 ≤ 0.1318 ∧ b 2 ≤ -0.0766 ∧
    b 3 ≤ 0 ∧ b 4 ≤ 0 := by
  norm_num [b,der,delta,bin,back,oneSeq,a5,a.eq_5,a.eq_4,a.eq_3,a.eq_2,a.eq_1]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [vb]

theorem lo_prod {x : ℝ} (h : 6 ≤ x) : 5 ≤ lo x * (5 + (x+1)*lo (x+1)) := by
  unfold lo
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ x^2-6*x+3 by nlinarith) (show 0 ≤ x+2 by linarith)]

theorem b_tail (i : ℕ) : 0 ≤ b (i+6) ∧ b (i+6) ≤ der a (i+6) := by
  let j := i+6
  have hj : 6 ≤ j := by unfold j; omega
  have H : b j = 5*(a j - a (j-1)) + der a j := by
    unfold j b delta
    rw [show i+6 = (i+1)+5 by omega, bin_zero, sub_zero]
    rfl
  have hp : 0 < a (j-1) := apos (i+1)
  have hr := R_spec hj
  have hh := (R_spec (j:=j+1) (by omega)).1
  push_cast at hh
  have hq := lo_prod (show 6 ≤ (j:ℝ) by exact_mod_cast hj)
  have hl : 5 ≤ R j * (5+((j:ℝ)+1)*R (j+1)) := by
    apply hq.trans
    have hl1 : 0 ≤ lo j := by unfold lo; positivity
    have hl2 : 0 ≤ lo ((j:ℝ)+1) := by unfold lo; positivity
    have hr0 := hl1.trans hr.1
    gcongr
    exact hr.1
  change 0 ≤ b j ∧ b j ≤ der a j
  rw [H,der, arat (j:=j+1) (by omega), Nat.add_sub_cancel, arat (j:=j) (by omega)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  · nlinarith [hr.2.1]

theorem rad_b : Rad b := by
  intro k
  rw [← summable_nat_add_iff 6]
  have H := (summable_nat_add_iff 6).mpr (rad_a.der k)
  apply H.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (b_tail i).1,abs_of_nonneg ((b_tail i).1.trans (b_tail i).2)]
  gcongr
  exact (b_tail i).2

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def w (t : ℝ) := t^5 - 3*t^2*G t + (1-t^2)/2*(G t+t*G1 t)
def w1 (t : ℝ) := ser b (1-t)
def w2 (t : ℝ) := -ser (der b) (1-t)
def w3 (t : ℝ) := ser (der (der b)) (1-t)

theorem Dom.w1_eq (h : Dom t) : w1 t = 5*t*G t-G1 t-t^4 := by
  have hs := le_of_lt (show |1-t| < 3/2 from h)
  have H := (((Gen.ofRad rad_a hs).delta.mul 5).add
    (Gen.ofRad rad_a.der hs)).sub (gen_bin (1-t))
  have e := (Gen.ofRad rad_b hs).eq H (fun _ => rfl)
  unfold w1 G G1
  linear_combination e

theorem Dom.dw (h : Dom t) : HasDerivAt w (w1 t) t := by
  have I := hasDerivAt_id' t
  have H := ((I.pow 5).sub (((I.pow 2).const_mul 3).mul h.d0)).add
    ((((I.pow 2).const_sub 1).div_const 2).mul (h.d0.add (I.mul h.d1)))
  convert H using 1
  rw [h.w1_eq]
  norm_num
  linear_combination -1/2 * h.ode

theorem Dom.dw1 (h : Dom t) : HasDerivAt w1 (w2 t) t := by
  simpa [Function.comp_def, w1, w2] using
    (rad_b.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))

theorem Dom.dw2 (h : Dom t) : HasDerivAt w2 (w3 t) t := by
  simpa [Function.comp_def, w2, w3] using
    ((rad_b.der.diff h).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))).neg

theorem Dom.w2_eq (h : Dom t) : w2 t = 5*G t + 5*t*G1 t - G2 t - 4*t^3 := by
  have I := hasDerivAt_id' t
  have H := ((((I.const_mul 5).mul h.d0).sub h.d1).sub (I.pow 4))
  have he := h.dw1.unique (H.congr_of_eventuallyEq (h.event.mono (fun u hu => hu.w1_eq)))
  norm_num at he
  linear_combination he

theorem w1_zero : w1 0 = 0 := by simp [dom_zero.w1_eq, G1_zero]
theorem w3_zero : w3 0 = 0 := by
  have I := hasDerivAt_id' (0:ℝ)
  have H := (((dom_zero.d0.const_mul 5).add ((I.const_mul 5).mul dom_zero.d1)).sub
    dom_zero.d2).sub ((I.pow 3).const_mul 4)
  have he := dom_zero.dw2.unique
    (H.congr_of_eventuallyEq (dom_zero.event.mono (fun u hu => hu.w2_eq)))
  norm_num [G1_zero,G3_zero] at he
  exact he

theorem w_zero : w 0 = G 0/2 := by simp [w]; ring
theorem w_one : w 1 = 1-3*v := by simp [w,G_one]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem ser_sub_le (hc : Rad c) (hs : s ∈ Icc (0:ℝ) 1) (m k : ℕ)
    (hh : ∀ i, c (i+k)*s^(i+k) ≤ s^m * c (i+k)) :
    ser c s - s^m * ser c 1 ≤ ∑ i ∈ Finset.range k, (c i * (s^i-s^m)) := by
  have H := (hc.sum (show |s| ≤ 3/2 by
    rw [abs_of_nonneg hs.1]; linarith [hs.2])).sub ((hc.sum
      (show |(1:ℝ)| ≤ 3/2 by norm_num)).mul_left (s^m))
  have H' : HasSum (fun i => c i * (s^i-s^m)) (ser c s - s^m*ser c 1) := by
    simpa [mul_sub,mul_comm] using H
  rw [← hasSum_nat_add_iff' k] at H'
  apply sub_nonpos.mp
  rw [← H'.tsum_eq]
  apply tsum_nonpos
  intro i
  linarith only [hh i]

theorem pow_sub_nn (hs : s ∈ Icc (0:ℝ) 1) {n m : ℕ} (h : n ≤ m) :
    0 ≤ s^n-s^m := sub_nonneg.mpr (pow_le_pow_of_le_one hs.1 hs.2 h)


end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem w3_le (ht : t ∈ Icc (0:ℝ) 1) : w3 t ≤ 0 := by
  let s := 1-t
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨by unfold s; linarith [ht.2], by unfold s; linarith [ht.1]⟩
  have h : ser (der (der b)) 1 = 0 := by simpa [w3] using w3_zero
  have H := ser_sub_le rad_b.der.der hs 3 4 (by
    intro i
    rw [mul_comm (s^3)]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1 hs.2 (by omega))
    simp only [der]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (b_tail i).1))
  rw [h,mul_zero,sub_zero] at H
  apply H.trans
  norm_num [Finset.sum_range_succ,der]
  obtain ⟨_,_,h₂,h₃,h₄⟩ := b_init
  linarith only [mul_nonpos_of_nonpos_of_nonneg (show b 2 ≤ 0 by linarith only [h₂])
    (pow_sub_nn hs (by decide : 0 ≤ 3)),
    mul_nonpos_of_nonpos_of_nonneg h₃ (pow_sub_nn hs (by decide : 1 ≤ 3)),
    mul_nonpos_of_nonpos_of_nonneg h₄ (pow_sub_nn hs (by decide : 2 ≤ 3))]

def cap (s : ℝ) := -0.05335*(1-s^5)+0.1318*(s-s^5)-0.0766*(s^2-s^5)

theorem w1_cap (ht : t ∈ Icc (0:ℝ) 1) : w1 t ≤ cap (1-t) := by
  let s := 1-t
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨by unfold s; linarith [ht.2], by unfold s; linarith [ht.1]⟩
  have h : ser b 1 = 0 := by simpa [w1] using w1_zero
  have H := ser_sub_le rad_b hs 5 6 (by
    intro i
    rw [mul_comm (s^5)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1 hs.2 (by omega)) (b_tail i).1)
  rw [h,mul_zero,sub_zero] at H
  apply H.trans
  change _ ≤ cap s
  norm_num [Finset.sum_range_succ, cap]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := b_init
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_sub_nn hs (by decide : 0 ≤ 5)),
    mul_le_mul_of_nonneg_right h₁ (pow_sub_nn hs (by decide : 1 ≤ 5)),
    mul_le_mul_of_nonneg_right h₂ (pow_sub_nn hs (by decide : 2 ≤ 5)),
    mul_nonpos_of_nonpos_of_nonneg h₃ (pow_sub_nn hs (by decide : 3 ≤ 5)),
    mul_nonpos_of_nonpos_of_nonneg h₄ (pow_sub_nn hs (by decide : 4 ≤ 5))]

theorem w1_le (ht : t ∈ Icc (0:ℝ) 1) : w1 t ≤ 0.0034 := by
  apply (w1_cap ht).trans
  unfold cap
  have ht' := sub_nonneg.mpr ht.2
  linarith only [sq_nonneg (0.1532*(1-t)-0.1318), pow_nonneg ht' 5]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

abbrev UnitI := Icc (0:ℝ) 1
variable {x y z u : ℝ}

theorem w1_concave : ConcaveOn ℝ UnitI w1 := by
  have D : ∀ x ∈ UnitI, HasDerivAt (deriv w1) (w3 x) x :=
    fun _ hx => (dom hx).dw2.congr_of_eventuallyEq
      ((dom hx).event.mono fun _ hu => hu.dw1.deriv)
  refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun _ hx => (dom hx).dw1.differentiableAt.differentiableWithinAt)
    (fun _ hx => (D _ hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change deriv (deriv w1) x ≤ 0
  rw [(D x hx).deriv]
  exact w3_le hx

theorem mv {f d : ℝ → ℝ} (h : ∀ r ∈ UnitI, HasDerivAt f (d r) r)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    ∃ r ∈ Ioo x y, d r * (y-x) = f y - f x := by
  have m := Icc_subset_Icc hx hy
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f d hxy
    (fun s hs => (h s (m hs)).continuousAt.continuousWithinAt)
    (fun s hs => h s (m (Ioo_subset_Icc_self hs)))
  exact ⟨r,hr,(eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

theorem mono_diff {f d : ℝ → ℝ} (h : ∀ r ∈ UnitI, HasDerivAt f (d r) r)
    (hh : ∀ r ∈ Ioo x y, 0 ≤ d r) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    f x ≤ f y := by
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨r,hr,he⟩ := mv h hx hy hlt
  rw [← sub_nonneg,← he]
  exact mul_nonneg (hh r hr) (sub_pos.mpr hlt).le

theorem w_min (hx : 0 ≤ x) (hz : z ≤ 1) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (w x) (w z) ≤ w y := by
  by_contra! h
  have hl := h.trans_le (min_le_left _ _)
  have hr := h.trans_le (min_le_right _ _)
  have D := fun r (h : r ∈ UnitI) => (dom h).dw
  obtain ⟨u,hu,eu⟩ := mv D hx (hyz.trans hz) (hxy.lt_of_ne (by rintro rfl; exact hl.false))
  obtain ⟨r,hr',er⟩ := mv D (hx.trans hxy) hz (hyz.lt_of_ne (by rintro rfl; exact hr.false))
  have n : w1 u < 0 := by
    by_contra! hn
    linarith [mul_nonneg hn (sub_nonneg.mpr hxy)]
  have m : 0 < w1 r := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hyz)]
  have up := hx.trans_lt hu.1
  have ur := hu.2.trans hr'.1
  have ru := hr'.2.trans_le hz
  have e := w1_concave.slope_anti_adjacent (x:=0) ⟨le_rfl,zero_le_one⟩
    ⟨(up.trans ur).le,ru.le⟩ up ur
  rw [w1_zero, sub_zero, sub_zero] at e
  exact (not_le.mpr (lt_trans (div_neg_of_neg_of_pos n up)
    (div_pos (by linarith) (sub_pos.mpr ur)))) e

theorem w_lip (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    w y - w x ≤ 0.0034 * (y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨r,hr,he⟩ := mv (fun _ h => (dom h).dw) hx hy hlt
  rw [← he]
  exact mul_le_mul_of_nonneg_right (w1_le ⟨hx.trans hr.1.le,hr.2.le.trans hy⟩)
    (sub_pos.mpr hlt).le

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def Kcap (s : ℝ) := -0.05335*s+0.0659*s^2-0.0766/3*s^3-0.00185/6*s^6

theorem dw_cap (s : ℝ) : HasDerivAt Kcap (cap s) s := by
  have I := hasDerivAt_id' s
  convert (((I.const_mul (-0.05335)).add ((I.pow 2).const_mul 0.0659)).sub
    ((I.pow 3).const_mul (0.0766/3))).sub ((I.pow 6).const_mul (0.00185/6)) using 1
  unfold cap
  norm_num
  ring

theorem w_drop : w (3/5) < w 0 := by
  have H : ∀ t ∈ UnitI,
      HasDerivAt (fun u => -Kcap (1-u)-w u) (cap (1-t)-w1 t) t := by
    intro t ht
    convert (((dw_cap (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).neg).sub
      (dom ht).dw using 1
    ring
  have h := mono_diff H (x:=0) (y:=3/5)
    (fun r hr => sub_nonneg.mpr (w1_cap ⟨hr.1.le,by linarith [hr.2]⟩))
    le_rfl (by norm_num) (by norm_num)
  unfold Kcap at h
  linarith

theorem w_order (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) (hl : 3/5 ≤ y) :
    w y ≤ w x := by
  have h := w_min (x:=0) le_rfl hy (by norm_num : (0:ℝ) ≤ 3/5) hl
  have hh := w_min (x:=0) le_rfl hy hx hxy
  rcases le_total (w 0) (w y) with h₁|h₁
  · rw [min_eq_left h₁] at h
    exact (w_drop.not_ge h).elim
  rwa [min_eq_right h₁] at hh

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def P3 (t : ℝ) := v+(4*v-2)*(1-t)+(19*v-5)/2*(1-t)^2+(529*v-179)/30*(1-t)^3

theorem tail_bounds (i : ℕ) :
    a 4 * (1/2:ℝ)^i ≤ a (i+4) ∧ a (i+4) ≤ a 4 * (61/100:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := R_bounds (j:=i+5) (by omega)
    rw [show i+1+4 = i+5 by omega,a.eq_6,pow_succ,pow_succ, ← mul_assoc,← mul_assoc,
      mul_comm (R (i+5))]
    exact ⟨mul_le_mul ih.1 h.1 (by norm_num) (apos i).le,
      mul_le_mul ih.2 h.2 (by linarith [h.1]) ((apos i).le.trans ih.2)⟩

theorem tail_sum (ht : t ∈ UnitI) :
    HasSum (fun i : ℕ => a (i+4)*(1-t)^(i+4)) (G t-P3 t) := by
  have H := (hasSum_nat_add_iff' 4).mpr (rad_a.sum (le_of_lt (show |1-t| < 3/2 from dom ht)))
  simpa [Finset.sum_range_succ, P3, G, a] using H

theorem G0_lower : 0.0616 ≤ G 0 := by
  have H := tail_sum (t:=0) (by simp [UnitI])
  have H' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (a 4)
  have hh := hasSum_le (f:=fun i : ℕ => a 4 * (1/2:ℝ)^i)
    (fun i => by simpa using (tail_bounds i).1) H' H
  norm_num [P3,a] at hh
  linarith [vb]

theorem G_tail (ht : t ∈ UnitI) : 0 ≤ G t-P3 t ∧ G t-P3 t ≤ (1-t)^4/90 := by
  have H := tail_sum ht
  have st := sub_nonneg.mpr ht.2
  have su : 1-t ≤ 1 := by linarith [ht.1]
  have H' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)).mul_left (a 4 * (1-t)^4)
  constructor
  · rw [← H.tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (apos i).le (pow_nonneg st _))
  apply le_trans (hasSum_le _ H H')
  · have h4 : a 4 * (1-61/100)⁻¹ ≤ 1/90 := by
      norm_num [a]; linarith [vb]
    linarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg st 4)]
  intro i
  rw [pow_add]
  have h := (tail_bounds i).2
  have h1 := mul_le_mul (show a (i+4) ≤ _ from h) (pow_le_one₀ st su (n:=i))
    (pow_nonneg st i) ((apos i).le.trans h)
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg st 4)]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem G_pos (ht : t ∈ UnitI) : 0 < G t := by
  have p : P3 t = (482*v-157)/15 + (249-759*v)/10*t +
      (312*v-102)/5*t^2 + (179-529*v)/30*t^3 := by unfold P3; ring
  have h₀ := ht.1
  have h₁ : 0 < (482*v-157)/15 := by linarith [vb]
  have h₂ : 0 < (249-759*v)/10 := by linarith [vb]
  have h₃ : 0 < (312*v-102)/5 := by linarith [vb]
  have h₄ : 0 < (179-529*v)/30 := by linarith [vb]
  apply lt_of_lt_of_le _ (sub_nonneg.mp (G_tail ht).1)
  rw [p]
  positivity

theorem G_radial (ht : t ∈ UnitI) : 0 < 3*G t-t*G1 t := by
  have st := sub_nonneg.mpr ht.2
  have u := Summable.sum_le_tsum (Finset.range 3) (f:=fun i => der a i * (1-t)^i)
    (by
      intro i hi
      simp only [Finset.mem_range,not_lt] at hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact mul_nonneg (mul_nonneg (by positivity) (apos j).le) (pow_nonneg st _))
    (rad_a.der.summable (le_of_lt (show |1-t| < 3/2 from dom ht)))
  norm_num [Finset.sum_range_succ,der,a] at u
  have h := (G_tail ht).1
  unfold P3 at h
  have p₀ : 0 < (482*v-157)/5 := by linarith [vb]
  have p₁ := mul_nonneg (show 0 ≤ (249-759*v)/5 by linarith [vb]) ht.1
  have p₂ := mul_nonneg (show 0 ≤ (312*v-102)/5 by linarith [vb]) (sq_nonneg t)
  unfold G1 ser der
  linarith only [h,p₀,p₁,p₂,mul_le_mul_of_nonneg_left u ht.1]

theorem w_pos (ht : t ∈ UnitI) : 0 < w t := by
  apply lt_of_lt_of_le _ (w_min le_rfl le_rfl ht.1 ht.2)
  rw [w_zero,w_one]
  exact lt_min (by linarith [G0_lower]) (by linarith [vb])

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def rem (t z u : ℝ) := (w (t+u*(z-t))-w t - u*(z-t)*w1 t) / (z-t)^2
def rem1 (t z u : ℝ) := (w1 (t+u*(z-t))-w1 t) / (z-t)
def W (t z : ℝ) := rem t z 1

theorem mix_mem (ht : t ∈ UnitI) (hz : z ∈ UnitI) (hu : u ∈ UnitI) :
    t+u*(z-t) ∈ UnitI := by
  constructor <;> nlinarith [ht.1,ht.2,hz.1,hz.2,hu.1,hu.2]

theorem drem (ht : t ∈ UnitI) (hz : z ∈ UnitI) (hu : u ∈ UnitI) :
    HasDerivAt (rem t z) (rem1 t z u) u := by
  have H := (dom (mix_mem ht hz hu)).dw
  have I := (hasDerivAt_id' u).mul_const (z-t)
  convert ((((H.comp u (I.const_add t)).sub_const (w t)).sub
    (I.mul_const (w1 t))).div_const ((z-t)^2)) using 1
  unfold rem1
  by_cases e : z = t
  · simp [e]
  field_simp

theorem W_anti (ht : t ∈ UnitI) (hz : z ∈ UnitI) (hx : x ∈ UnitI) (hy : y ∈ UnitI)
    (htz : z ≠ t) (hxy : y ≠ x) (htx : t ≤ x) (hzy : z ≤ y)
    (hsep : t ≤ z ∨ t = x) : W x y ≤ W t z := by
  have hs : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ rem1 t z r - rem1 x y r := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have e : ∀ a b : ℝ, b ≠ a → rem1 a b r =
        r*slope w1 a (a+r*(b-a)) := by
      intro a b hba
      unfold rem1
      rw [slope_def_field, add_sub_cancel_left]
      have := hr.1
      field_simp
    rw [sub_nonneg, e t z htz, e x y hxy]
    apply mul_le_mul_of_nonneg_left _ hr.1.le
    have ht' := mix_mem ht hz hr'
    have hx' := mix_mem hx hy hr'
    have h₁ : t+r*(z-t) ≠ t := by
      simpa using mul_ne_zero hr.1.ne' (sub_ne_zero.mpr htz)
    have h₂ : x+r*(y-x) ≠ x := by
      simpa using mul_ne_zero hr.1.ne' (sub_ne_zero.mpr hxy)
    have H : t+r*(z-t) ≤ x+r*(y-x) := by nlinarith [hr.1,hr.2]
    rcases hsep with h|rfl
    · have h₃ : t ≠ x+r*(y-x) := by
        have := h.lt_of_ne (Ne.symm htz)
        nlinarith [hr.1]
      apply le_trans _ (w1_concave.slope_anti ht ⟨ht',h₁⟩ ⟨hx',Ne.symm h₃⟩ H)
      rw [slope_comm _ x, slope_comm _ t]
      exact w1_concave.slope_anti hx' ⟨ht,h₃⟩ ⟨hx,Ne.symm h₂⟩ htx
    · exact w1_concave.slope_anti ht ⟨ht',h₁⟩ ⟨hx',h₂⟩ H
  have H := mono_diff (fun r hr => (drem ht hz hr).sub (drem hx hy hr))
    hs le_rfl le_rfl zero_le_one
  have e (x y : ℝ) : rem x y 0 = 0 := by simp [rem]
  simpa [W,e] using H

end BoundaryArea.Odd
end
