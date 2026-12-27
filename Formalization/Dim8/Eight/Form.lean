import Eight.Digits

/-! 用两个变量的非负整系数表达式建立精确符号检验。
每一个表达式在自然数及实数上的取值共享同一组单项式。 -/
noncomputable section
namespace BoundaryArea.Packed
open Finset
set_option maxHeartbeats 1800000

def Represents (d e : ℕ) (N : ℕ → ℕ → ℕ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (a i j : ι → ℕ),
   (∀ t ∈ s, i t ≤ d ∧ j t ≤ e) ∧
   (∀ x y, N x y = ∑ t ∈ s, a t * x^(i t) * y^(j t)) ∧
   (∀ x y, R x y = ∑ t ∈ s, (a t:ℝ) * x^(i t) * y^(j t))

structure Form where
  d : ℕ
  e : ℕ
  N : ℕ → ℕ → ℕ
  R : ℝ → ℝ → ℝ
  ok : Represents d e N R

namespace Form
def mono (a i j : ℕ) : Form :=
  ⟨i,j,fun x y => a*x^i*y^j,fun x y => (a:ℝ)*x^i*y^j,
    ⟨Unit,{()},fun _ => a,fun _ => i,fun _ => j,by simp⟩⟩

def X := mono 1 1 0
def Y := mono 1 0 1
def C (a : ℕ) := mono a 0 0

@[simp] theorem C_R (a : ℕ) (x y : ℝ) : (C a).R x y = a := by simp [C,mono]
@[simp] theorem X_R (x y : ℝ) : X.R x y = x := by simp [X,mono]
@[simp] theorem Y_R (x y : ℝ) : Y.R x y = y := by simp [Y,mono]

theorem plus {d e N R d' e' N' R'} (h : Represents d e N R) (h' : Represents d' e' N' R') :
    Represents (max d d') (max e e') (fun x y => N x y + N' x y)
      (fun x y => R x y + R' x y) := by
  obtain ⟨ι,s,a,i,j,hs,ns,rs⟩ := h
  obtain ⟨κ,t,b,k,l,ht,nt,rt⟩ := h'
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim a b,Sum.elim i k,Sum.elim j l,?_,?_,?_⟩
  · rintro (z|z) hz
    · have hz' := hs z (by simpa using hz)
      exact ⟨le_max_of_le_left hz'.1,le_max_of_le_left hz'.2⟩
    · have hz' := ht z (by simpa using hz)
      exact ⟨le_max_of_le_right hz'.1,le_max_of_le_right hz'.2⟩
  · intro x y
    dsimp only
    rw [ns,nt,sum_disjSum]; rfl
  · intro x y
    dsimp only
    rw [rs,rt,sum_disjSum]; rfl

theorem times {d e N R d' e' N' R'} (h : Represents d e N R) (h' : Represents d' e' N' R') :
    Represents (d+d') (e+e') (fun x y => N x y * N' x y)
      (fun x y => R x y * R' x y) := by
  obtain ⟨ι,s,a,i,j,hs,ns,rs⟩ := h
  obtain ⟨κ,t,b,k,l,ht,nt,rt⟩ := h'
  refine ⟨ι × κ,s ×ˢ t,fun z => a z.1*b z.2,fun z => i z.1+k z.2,fun z => j z.1+l z.2,
    ?_,?_,?_⟩
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact ⟨Nat.add_le_add (hs u hu).1 (ht v hv).1,Nat.add_le_add (hs u hu).2 (ht v hv).2⟩
  · intro x y
    dsimp only
    rw [ns,nt,sum_mul_sum,sum_product]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp only [pow_add]
    ring
  · intro x y
    dsimp only
    rw [rs,rt,sum_mul_sum,sum_product]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp only [pow_add,Nat.cast_mul]
    ring

theorem power (a : Form) (n : ℕ) :
    Represents (a.d*n) (a.e*n) (fun x y => a.N x y ^ n) (fun x y => a.R x y ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero,pow_zero]
    simpa [C,mono] using (C 1).ok
  | succ n ih =>
    simp only [mul_add,mul_one,pow_succ]
    exact times ih a.ok

instance : Add Form := ⟨fun a b => ⟨_,_,_,_,plus a.ok b.ok⟩⟩
instance : Mul Form := ⟨fun a b => ⟨_,_,_,_,times a.ok b.ok⟩⟩
instance : Pow Form ℕ := ⟨fun a n => ⟨_,_,_,_,power a n⟩⟩
@[simp] theorem add_R (a b : Form) (x y : ℝ) : (a+b).R x y = a.R x y + b.R x y := rfl
@[simp] theorem mul_R (a b : Form) (x y : ℝ) : (a*b).R x y = a.R x y * b.R x y := rfl
@[simp] theorem pow_R (a : Form) (n : ℕ) (x y : ℝ) : (a^n).R x y = a.R x y ^ n := rfl

theorem unpack (a : Form) (b : ℕ) (hd : a.d < 32) (he : a.e < 32) :
    ∃ c : ℕ → ℕ, (∀ k < 1024, c k ≤ a.N 1 1) ∧
      a.N b (b^32) = encode b 1024 c ∧
      ∀ x y, a.R x y = ∑ k ∈ range 1024, (c k:ℝ)*x^(k%32)*y^(k/32) := by
  obtain ⟨ι,s,f,i,j,h,hn,hr⟩ := a.ok
  let code := fun t => i t + 32*j t
  have hc (t) (ht : t ∈ s) : code t ∈ range 1024 := by
    have hh := h t ht
    rw [mem_range]
    unfold code
    omega
  let c := fun k => ∑ t ∈ s, if code t = k then f t else 0
  refine ⟨c,?_,?_,?_⟩
  · intro k _
    rw [hn]
    apply sum_le_sum
    intro t _
    simp only [one_pow,mul_one]
    split <;> omega
  · rw [hn]
    unfold encode c
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    simp only [sum_ite_eq,hc t ht, if_true]
    unfold code
    rw [pow_add,pow_mul,mul_assoc]
  · intro x y
    rw [hr]
    unfold c
    simp only [Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    simp only [sum_ite_eq,hc t ht, if_true]
    have h₀ := h t ht
    rw [show code t % 32 = i t by unfold code; omega,
        show code t / 32 = j t by unfold code; omega]

def check (p q : Form) : Bool :=
  let b := 2^256
  let M := mask 255 1024
  decide (p.d < 32 ∧ p.e < 32 ∧ q.d < 32 ∧ q.e < 32 ∧
    p.N 1 1 < 2^255 ∧ q.N 1 1 < 2^255 ∧
    (M + q.N b (b^32) - p.N b (b^32)) &&& M = M)

theorem valid {p q : Form} (h : check p q = true) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.R x y ≤ q.R x y := by
  unfold check at h
  dsimp only at h
  obtain ⟨hd,he,hd',he',hp,hq,hm⟩ := of_decide_eq_true h
  obtain ⟨f,hf,nf,rf⟩ := p.unpack (2^256) hd he
  obtain ⟨g,hg,ng,rg⟩ := q.unpack (2^256) hd' he'
  rw [nf,ng] at hm
  rw [rf,rg]
  apply sum_le_sum
  intro i hi
  have hfg := digit_le (r:=255) (n:=1024) (p:=f) (q:=g)
    (fun j hj => (hf j hj).trans_lt hp) (fun j hj => (hg j hj).trans_lt hq) hm (mem_range.mp hi)
  gcongr

end Form
end BoundaryArea.Packed
end
