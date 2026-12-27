import Five.Setup
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! 五维角权的解析构造。系数由不动点递推确定，角权的一、二阶导数估计由幂级数的符号得到。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def lo (_j : ℝ) : ℝ := 1/2
def dn (j x : ℝ) := 3*j^2+13*j+16 - (j+1)*(2*j+4)*x
def frac (j x : ℝ) := (j^2+5*j+10)/dn j x

theorem lo_le {j : ℝ} (_hj : 4 ≤ j) : lo j ≤ 3/5 := by norm_num [lo]

theorem dn_pos {j x : ℝ} (hj : 3 ≤ j) (hx : x ≤ 3/5) : 0 < dn j x := by
  unfold dn
  nlinarith [mul_nonneg (show 0 ≤ (j+1)*(2*j+4) by nlinarith)
    (sub_nonneg.mpr hx)]

theorem frac_mono {j x y : ℝ} (hj : 3 ≤ j) (h : x ≤ y) (hy : y ≤ 3/5) :
    frac j x ≤ frac j y := by
  apply div_le_div_of_nonneg_left (by nlinarith) (dn_pos hj hy)
  unfold dn
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by nlinarith)) _

theorem frac_lo {j : ℝ} (hj : 3 ≤ j) : lo j ≤ frac j (lo (j+1)) := by
  unfold frac
  rw [le_div_iff₀ (dn_pos hj (lo_le (by linarith)))]
  unfold lo dn
  norm_num
  nlinarith

theorem frac_hi {j : ℝ} (hj : 4 ≤ j) : frac j (3/5) ≤ 3/5 := by
  unfold frac
  rw [div_le_iff₀ (dn_pos (by linarith : 3 ≤ j) le_rfl)]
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

theorem ratios_exist : ∃ r : ℕ → ℝ, ∀ i : ℕ, lo (i+4 : ℝ) ≤ r i ∧
    r i ≤ 3/5 ∧ r i = frac (i+4 : ℝ) (r (i+1)) := by
  letI : ∀ i : ℕ, Fact (lo (i+4 : ℝ) ≤ 3/5) := fun i =>
    ⟨lo_le (by simp)⟩
  let X := ∀ i : ℕ, Icc (lo (i+4 : ℝ)) (3/5)
  let T : X →o X := {
    toFun := fun r i => ⟨frac (i+4 : ℝ) (r (i+1)), by
      have h := (r (i+1)).property
      have hj : 4 ≤ (i+4 : ℝ) := by simp
      constructor
      · refine (frac_lo (by linarith : 3 ≤ (i+4 : ℝ))).trans
          (frac_mono (by linarith) ?_ h.2)
        exact h.1
      · exact (frac_mono (by linarith) h.2 le_rfl).trans (frac_hi hj)⟩
    monotone' := by
      intro r q h i
      exact frac_mono (by linarith [(Nat.cast_nonneg (α := ℝ) i)] : 3 ≤ (i+4 : ℝ)) (h (i+1)) (q (i+1)).property.2 }
  exact ⟨fun i => (T.lfp i).val, fun i => ⟨(T.lfp i).property.1, (T.lfp i).property.2,
    congrArg Subtype.val (congrFun (T.map_lfp.symm) i)⟩⟩

def R : ℕ → ℝ := fun j => if j = 3 then frac 3 (ratios_exist.choose 0)
  else ratios_exist.choose (j-4)

theorem R_spec {j : ℕ} (hj : 4 ≤ j) :
    lo j ≤ R j ∧ R j ≤ 3/5 ∧ R j = frac j (R (j+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := ratios_exist.choose_spec i
  simp only [R, if_neg (show 4+i ≠ 3 by omega), if_neg (show 4+i+1 ≠ 3 by omega),
    show 4+i-4 = i by omega, show 4+i+1-4 = i+1 by omega, Nat.cast_add, Nat.cast_ofNat]
  rwa [add_comm (4:ℝ)]

theorem R3 : R 3 = frac 3 (R 4) := by norm_num [R]

theorem R3_bounds : 17/31 ≤ R 3 ∧ R 3 ≤ 17/29 := by
  have h := R_spec (j:=4) le_rfl
  rw [R3]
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

theorem R_bounds {j : ℕ} (hj : 3 ≤ j) : 1/2 ≤ R j ∧ R j ≤ 61/100 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    exact ⟨by linarith [R3_bounds.1], by linarith [R3_bounds.2]⟩
  have H := R_spec h
  refine ⟨le_trans ?_ H.1, by linarith [H.2.1]⟩
  exact le_rfl

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def v : ℝ := (22-12*R 3)/(51-28*R 3)

theorem vb : 0.43257 ≤ v ∧ v ≤ 0.43271 := by
  have H := R3_bounds
  unfold v
  have hp : 0 < 51-28*R 3 := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def a : ℕ → ℝ
  | 0 => v
  | 1 => 4*v-2
  | 2 => (28*v-12)/3
  | j+3 => R (j+3) * a (j+2)

theorem a3 : a 3 = (51*v-22)/3 := by
  rw [a, a]
  have hp : 0 < 51-28*R 3 := by linarith [R3_bounds]
  have hv : v = (22-12*R 3)/(51-28*R 3) := rfl
  change R 3 * _ = _
  rw [eq_div_iff hp.ne'] at hv
  linarith

theorem apos (j : ℕ) : 0 < a (j+2) := by
  induction j with
  | zero => norm_num [a]; linarith [vb]
  | succ j ih =>
    rw [show j+1+2 = j+3 by omega, a]
    exact mul_pos (by linarith [(R_bounds (j:=j+3) (by omega)).1]) ih

theorem arat {j : ℕ} (hj : 3 ≤ j) : a j = R j * a (j-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem rec_a {j : ℕ} (hj : 3 ≤ j) :
    (j+1:ℝ)*(2*j+4)*a (j+1) = (3*(j:ℝ)^2+13*j+16)*a j -
      ((j:ℝ)^2+5*j+10)*a (j-1) := by
  have he : R j = frac j (R (j+1)) := by
    rcases hj.eq_or_lt with h|h
    · subst j; norm_num; exact R3
    exact (R_spec h).2.2
  have hd := dn_pos (show 3 ≤ (j:ℝ) by exact_mod_cast hj)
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
      by_cases hi : i < 2
      · interval_cases i <;> rw [abs_le] <;> norm_num [a] <;> constructor <;> linarith [vb]
      have hr := R_bounds (j:=i+1) (by omega)
      rw [arat (by omega : 3 ≤ i+1), abs_mul, Nat.add_sub_cancel,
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

def bin := delta (delta oneSeq)
theorem gen_bin (s : ℝ) : Gen s bin ((1-s)^2) := by
  convert (gen_one s).delta.delta using 1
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

theorem bin_zero (j : ℕ) : bin (j+3) = 0 := by
  simp [bin,delta,back,oneSeq]

theorem ode_coeff (j : ℕ) :
    2 * back (der (der a)) j - 3 * back (back (der (der a))) j +
        back (back (back (der (der a)))) j +
      (4 * der a j - 16 * back (der a) j + 8 * back (back (der a)) j) -
      16 * delta a j = -8 * bin j := by
  by_cases hj : j < 3
  · interval_cases j <;>
      norm_num [der, delta, bin, back, oneSeq, a3, a.eq_3, a.eq_2, a.eq_1] <;> ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hj)
  have h := rec_a (j:=i+3) (by omega)
  rw [bin_zero]
  simp only [der, back, delta, Nat.succ_sub_one] at *
  push_cast at *
  linear_combination h

theorem ode_s (hs : |s| ≤ 3/2) :
    (2*s-3*s^2+s^3)*ser (der (der a)) s +
      (4-16*s+8*s^2)*ser (der a) s - 16*(1-s)*ser a s = -8*(1-s)^2 := by
  have C := Gen.ofRad rad_a hs
  have D := Gen.ofRad rad_a.der hs
  have E := Gen.ofRad rad_a.der.der hs
  have H := ((((E.back.mul 2).sub (E.back.back.mul 3)).add E.back.back.back).add
    (((D.mul 4).sub (D.back.mul 16)).add (D.back.back.mul 8))).sub (C.delta.mul 16)
  linear_combination H.eq ((gen_bin s).mul (-8)) ode_coeff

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
    t*(1-t^2)*G2 t + (4-8*t^2)*G1 t - 16*t*G t = -8*t^2 := by
  unfold G G1 G2
  linear_combination ode_s (show |1-t| ≤ 3/2 from le_of_lt h)

theorem Dom.ode1 (h : Dom t) :
    t*(1-t^2)*G3 t + (5-11*t^2)*G2 t - 32*t*G1 t - 16*G t = -16*t := by
  have I := hasDerivAt_id' t
  have H := (((I.mul ((I.pow 2).const_sub 1)).mul h.d2).add
    ((((I.pow 2).const_mul 8).const_sub 4).mul h.d1)).sub
      ((I.const_mul 16).mul h.d0)
  have hh := ((I.pow 2).const_mul (-8)).congr_of_eventuallyEq (h.event.mono
    (fun u hu => hu.ode))
  have e := H.unique hh
  norm_num at e
  linear_combination e

theorem dom_zero : Dom 0 := by norm_num [Dom]
theorem dom_one : Dom 1 := by norm_num [Dom]

theorem G1_zero : G1 0 = 0 := by
  linarith [dom_zero.ode]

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

abbrev UnitI := Icc (0:ℝ) 1

theorem R54 : 10/19 ≤ R 5 ∧ R 5 ≤ 25/44 ∧ 23/43 ≤ R 4 ∧ R 4 ≤ 9/16 := by
  have h6 := R_spec (j:=6) (by decide)
  have h5 := R_spec (j:=5) (by decide)
  have H : 10/19 ≤ R 5 ∧ R 5 ≤ 25/44 := by
    rw [h5.2.2]
    constructor
    · refine le_trans ?_ (frac_mono (by norm_num) h6.1 h6.2.1)
      norm_num [lo,frac,dn]
    · refine le_trans (frac_mono (by norm_num) h6.2.1 le_rfl) ?_
      norm_num [frac,dn]
  refine ⟨H.1,H.2,?_⟩
  rw [(R_spec (j:=4) le_rfl).2.2]
  constructor
  · refine le_trans ?_ (frac_mono (by norm_num) h5.1 h5.2.1)
    norm_num [lo,frac,dn]
  · refine le_trans (frac_mono (by norm_num) H.2 (by norm_num)) ?_
    norm_num [frac,dn]

def b (j : ℕ) := 3*delta a j + der a j - bin j

theorem b_init : b 0 ≤ 0.03 ∧ b 1 ≤ 0 ∧ b 2 ≤ 0 ∧ b 3 ≤ 0 := by
  have hr : R 3 ≤ 4/7 := by
    rw [R3]
    refine le_trans (frac_mono le_rfl R54.2.2.2 (by norm_num)) ?_
    norm_num [frac,dn]
  have hr' : 0 < 51-28*R 3 := by linarith
  have hv : v ≤ 106/245 := by unfold v; rw [div_le_iff₀ hr']; linarith
  have h4 := rec_a (j:=3) le_rfl
  norm_num [b,der,delta,bin,back,oneSeq,a3,a.eq_3,a.eq_2,a.eq_1] at h4 ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [vb]

theorem ratio_prod {j : ℕ} (hj : 4 ≤ j) :
    3 ≤ R j * (3+((j:ℝ)+1)*R (j+1)) := by
  rcases hj.eq_or_lt with h | h
  · subst j
    norm_num
    have H := R54.2.2.1
    have H' := R54.1
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr H')]
  have hr := (R_bounds (j:=j) (by omega)).1
  have hs := (R_bounds (j:=j+1) (by omega)).1
  have hj' : 5 ≤ (j:ℝ) := by exact_mod_cast (show 5 ≤ j by omega)
  have h0 : 3 ≤ ((j:ℝ)+1)*R (j+1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ R j by linarith)]

theorem b_tail (i : ℕ) : 0 ≤ b (i+4) ∧ b (i+4) ≤ der a (i+4) := by
  let j := i+4
  have hj : 4 ≤ j := by unfold j; omega
  have H : b j = 3*(a j - a (j-1)) + der a j := by
    unfold j b delta
    rw [show i+4 = (i+1)+3 by omega, bin_zero, sub_zero]
    rfl
  have hp : 0 < a (j-1) := apos (i+1)
  have hr := R_spec hj
  have hl := ratio_prod hj
  change 0 ≤ b j ∧ b j ≤ der a j
  rw [H,der, arat (j:=j+1) (by omega), Nat.add_sub_cancel, arat (j:=j) (by omega)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  · nlinarith [hr.2.1]

theorem rad_b : Rad b := by
  intro k
  rw [← summable_nat_add_iff 4]
  have H := (summable_nat_add_iff 4).mpr (rad_a.der k)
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

def w (t : ℝ) := t^3 - 2*t^2*G t + (1-t^2)/2*(G t+t*G1 t)
def w1 (t : ℝ) := ser b (1-t)
def w2 (t : ℝ) := -ser (der b) (1-t)
def w3 (t : ℝ) := ser (der (der b)) (1-t)

theorem Dom.w1_eq (h : Dom t) : w1 t = 3*t*G t-G1 t-t^2 := by
  have hs := le_of_lt (show |1-t| < 3/2 from h)
  have H := (((Gen.ofRad rad_a hs).delta.mul 3).add
    (Gen.ofRad rad_a.der hs)).sub (gen_bin (1-t))
  have e := (Gen.ofRad rad_b hs).eq H (fun _ => rfl)
  unfold w1 G G1
  linear_combination e

theorem Dom.dw (h : Dom t) : HasDerivAt w (w1 t) t := by
  have I := hasDerivAt_id' t
  have H := ((I.pow 3).sub (((I.pow 2).const_mul 2).mul h.d0)).add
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

theorem Dom.w2_eq (h : Dom t) : w2 t = 3*G t + 3*t*G1 t - G2 t - 2*t := by
  have I := hasDerivAt_id' t
  have H := ((((I.const_mul 3).mul h.d0).sub h.d1).sub (I.pow 2))
  have he := h.dw1.unique (H.congr_of_eventuallyEq (h.event.mono (fun u hu => hu.w1_eq)))
  norm_num at he
  linear_combination he

theorem w1_zero : w1 0 = 0 := by simp [dom_zero.w1_eq, G1_zero]
theorem w_zero : w 0 = G 0/2 := by simp [w]; ring
theorem w_one : w 1 = 1-2*v := by simp [w,G_one]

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

variable {t x y : ℝ}
def P1 (t : ℝ) := v+(4*v-2)*(1-t)
theorem tail_bounds (i : ℕ) :
    a 2 * (1/2:ℝ)^i ≤ a (i+2) ∧ a (i+2) ≤ a 2 * (61/100:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := R_bounds (j:=i+3) (by omega)
    rw [show i+1+2 = i+3 by omega,a.eq_4,pow_succ,pow_succ, ← mul_assoc,← mul_assoc,
      mul_comm (R (i+3))]
    exact ⟨mul_le_mul ih.1 h.1 (by norm_num) (apos i).le,
      mul_le_mul ih.2 h.2 (by linarith [h.1]) ((apos i).le.trans ih.2)⟩

theorem tail_sum (ht : t ∈ UnitI) :
    HasSum (fun i : ℕ => a (i+2)*(1-t)^(i+2)) (G t-P1 t) := by
  have H := (hasSum_nat_add_iff' 2).mpr (rad_a.sum (le_of_lt (show |1-t| < 3/2 from dom ht)))
  simpa [Finset.sum_range_succ, P1, G, a] using H

theorem G0_lower : 0.21 ≤ G 0 := by
  have H := tail_sum (t:=0) (by simp [UnitI])
  have H' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (a 2)
  have hh := hasSum_le (f:=fun i : ℕ => a 2 * (1/2:ℝ)^i)
    (fun i => by simpa using (tail_bounds i).1) H' H
  norm_num [P1,a] at hh
  linarith [vb]

theorem G_upper (ht : t ∈ UnitI) : G t - P1 t ≤ 0.101 := by
  have H := tail_sum ht
  have H' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)).mul_left (a 2)
  apply le_trans (hasSum_le _ H H')
  · norm_num [a]; linarith [vb]
  intro i
  have h := (tail_bounds i).2
  have h0 := sub_nonneg.mpr ht.2
  exact (mul_le_of_le_one_right (apos i).le
    (pow_le_one₀ h0 (by linarith [ht.1]))).trans h

theorem G0_upper : G 0 ≤ 0.27 := by
  have h := G_upper (t:=0) (by simp [UnitI])
  unfold P1 at h; linarith [vb]

theorem G2_pos (ht : t ∈ UnitI) : 0 ≤ G2 t := by
  unfold G2 ser
  have hs := sub_nonneg.mpr ht.2
  exact tsum_nonneg fun i => mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (apos i).le)) (pow_nonneg hs _)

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

theorem G1_mono (hx : x ∈ UnitI) (hy : y ∈ UnitI) (hxy : x ≤ y) : G1 x ≤ G1 y :=
  mono_diff (d:=G2) (fun _ h => (dom h).d1)
    (fun _ h => G2_pos ⟨hx.1.trans h.1.le, h.2.le.trans hy.2⟩) hx.1 hy.2 hxy

theorem G_incr (hx : x ∈ UnitI) (hy : y ∈ UnitI) (hxy : x ≤ y) : G x ≤ G y :=
  mono_diff (d:=G1) (fun _ h => (dom h).d0)
    (fun _ h => G1_zero.symm.le.trans (G1_mono (by simp [UnitI])
      ⟨hx.1.trans h.1.le, h.2.le.trans hy.2⟩ (hx.1.trans h.1.le))) hx.1 hy.2 hxy

theorem G_lb (ht : t ∈ UnitI) : 0.21 ≤ G t :=
  G0_lower.trans (G_incr (by simp [UnitI]) ht ht.1)

theorem G_ub (ht : t ∈ UnitI) : G t ≤ v :=
  (G_incr ht (by simp [UnitI]) ht.2).trans_eq G_one

theorem G1_ub (ht : t ∈ UnitI) : G1 t ≤ 0.271 := by
  have h := G1_mono ht (by simp [UnitI]) ht.2
  linarith [G1_one,vb]

theorem G_radial (ht : t ∈ UnitI) : 0 < G t-t*G1 t := by
  have h := tail_sum ht
  have h0 := sub_nonneg.mpr ht.2
  have h1 : 0 ≤ G t - P1 t := by
    rw [← h.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (apos i).le (pow_nonneg h0 _)
  unfold P1 at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (G1_mono ht (by simp [UnitI]) ht.2) ht.1,
    congrArg (fun z : ℝ => t*z) G1_one, vb.1]

theorem G_pos (ht : t ∈ UnitI) : 0 < G t := by linarith [G_lb ht]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

variable {t x y : ℝ}
theorem w1_le (ht : t ∈ UnitI) : w1 t ≤ 0.03 := by
  let s := 1-t
  have hs : s ∈ UnitI := ⟨by unfold s; linarith [ht.2], by unfold s; linarith [ht.1]⟩
  have h : ser b 1 = 0 := by simpa [w1] using w1_zero
  have H := ser_sub_le rad_b hs 3 4 (by
    intro i
    rw [mul_comm (s^3)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1 hs.2 (by omega)) (b_tail i).1)
  rw [h,mul_zero,sub_zero] at H
  apply H.trans
  norm_num [Finset.sum_range_succ]
  obtain ⟨h₀,h₁,h₂,_⟩ := b_init
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_sub_nn hs (by decide : 0 ≤ 3)),
    mul_nonpos_of_nonpos_of_nonneg h₁ (pow_sub_nn hs (by decide : 1 ≤ 3)),
    mul_nonpos_of_nonpos_of_nonneg h₂ (pow_sub_nn hs (by decide : 2 ≤ 3)),
    pow_nonneg hs.1 3]

theorem w2_lb (ht : t ∈ UnitI) : -0.054 ≤ w2 t := by
  let s := 1-t
  have hs : s ∈ UnitI := ⟨by unfold s; linarith [ht.2], by unfold s; linarith [ht.1]⟩
  have h : ser (der b) 1 ≤ 0.054 := by
    have h₁ := dom_zero.w2_eq
    have h₂ := dom_zero.ode1
    norm_num [w2] at h₁ h₂
    linarith [G0_upper]
  have H := ser_sub_le rad_b.der hs 2 3 (by
    intro i
    rw [mul_comm (s^2)]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1 hs.2 (by omega))
    exact mul_nonneg (by positivity) (b_tail i).1)
  norm_num [Finset.sum_range_succ, der] at H
  have hc := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  change -0.054 ≤ -ser (der b) s
  obtain ⟨_,h₁,h₂,_⟩ := b_init
  linarith only [H,hc,pow_le_one₀ hs.1 hs.2 (n:=2),
    mul_nonpos_of_nonpos_of_nonneg h₁ (pow_sub_nn hs (by decide : 0 ≤ 2)),
    mul_nonpos_of_nonpos_of_nonneg h₂ (pow_sub_nn hs (by decide : 1 ≤ 2))]

theorem w1_lb (ht : t ∈ UnitI) : -0.054*t ≤ w1 t := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, w1_zero, mul_zero]
  obtain ⟨r,hr,he⟩ := mv (d:=w2) (f:=w1) (fun _ h => (dom h).dw1) le_rfl ht.2 hp
  linarith only [he, w1_zero,
    mul_le_mul_of_nonneg_right (w2_lb ⟨hr.1.le,hr.2.le.trans ht.2⟩) hp.le]

theorem w_pos (ht : t ∈ UnitI) : 0 < w t := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he,w_zero]; linarith [G0_lower]
  obtain ⟨r,hr,he⟩ := mv (d:=w1) (f:=w) (fun _ h => (dom h).dw) le_rfl ht.2 hp
  have hr' : r ∈ UnitI := ⟨hr.1.le,hr.2.le.trans ht.2⟩
  have hl : -0.054 ≤ w1 r := by linarith [w1_lb hr',hr'.2]
  linarith only [he,w_zero,G0_lower,mul_le_mul_of_nonneg_right hl hp.le,ht.2]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

variable {t z x y : ℝ}

def W (t z : ℝ) := (w z-w t-(z-t)*w1 t)/(z-t)^2

theorem diff_bound (hx : x ∈ UnitI) (hy : y ∈ UnitI) (h : x ≤ y) :
    -0.054*(y-x) ≤ w1 y - w1 x := by
  rcases h.eq_or_lt with he|hh
  · simp [he]
  obtain ⟨r,hr,he⟩ := mv (d:=w2) (f:=w1) (fun _ hu => (dom hu).dw1) hx.1 hy.2 hh
  rw [← he]
  exact mul_le_mul_of_nonneg_right (w2_lb ⟨hx.1.trans hr.1.le,hr.2.le.trans hy.2⟩)
    (sub_nonneg.mpr hh.le)

theorem W_lower (ht : t ∈ UnitI) (hz : z ∈ UnitI) : -0.027 ≤ W t z := by
  by_cases he : z = t
  · simp [W,he]; norm_num
  rw [W,le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
  let f := fun u => w u-(u-t)*w1 t+0.027*(u-t)^2
  let d := fun u => w1 u-w1 t+0.054*(u-t)
  have D : ∀ r ∈ UnitI, HasDerivAt f (d r) r := by
    intro r hr
    have I := (hasDerivAt_id' r).sub_const t
    refine (((dom hr).dw.sub (I.mul_const (w1 t))).add
      ((I.pow 2).const_mul 0.027)).congr_deriv ?_
    unfold d
    ring
  rcases lt_or_gt_of_ne he with h|h
  · obtain ⟨r,hr,hh⟩ := mv D hz.1 ht.2 h
    have h₁ : d r ≤ 0 := by
      unfold d
      linarith only [diff_bound ⟨hz.1.trans hr.1.le,hr.2.le.trans ht.2⟩ ht hr.2.le]
    have h₂ := mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr h.le)
    rw [hh] at h₂
    unfold f at h₂
    linarith only [h₂]
  obtain ⟨r,hr,hh⟩ := mv D ht.1 hz.2 h
  have h₁ : 0 ≤ d r := by
    unfold d
    linarith only [diff_bound ht ⟨ht.1.trans hr.1.le,hr.2.le.trans hz.2⟩ hr.1.le]
  have h₂ := mul_nonneg h₁ (sub_nonneg.mpr h.le)
  rw [hh] at h₂
  unfold f at h₂
  linarith only [h₂]

end BoundaryArea.Odd
end
