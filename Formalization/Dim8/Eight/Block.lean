import Eight.Rectangle

noncomputable section
namespace BoundaryArea.Packed
open Form Set
set_option maxHeartbeats 1500000

structure Block (d e : ℕ) where
  H : Hom
  f : ℝ → ℝ → ℝ
  eq : ∀ (U V S T : Form) (x y u v : ℝ), U.R x y = u * V.R x y → S.R x y = v * T.R x y →
    (H U V S T).R x y = (V.R x y)^d * (T.R x y)^e * f u v

namespace Block
variable {d e : ℕ}
def atom (d e a i j : ℕ) (hi : i ≤ d := by decide) (hj : j ≤ e := by decide) : Block d e where
  H U V S T := C a * U^i * V^(d-i) * S^j * T^(e-j)
  f u v := a*u^i*v^j
  eq U V S T x y u v hu hv := by
    simp only [mul_R,pow_R,C_R,hu,hv,mul_pow]
    calc
      _ = (V.R x y)^(i+(d-i)) * (T.R x y)^(j+(e-j)) * ((a:ℝ)*u^i*v^j) := by
        rw [pow_add,pow_add];ring
      _ = _ := by rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]

def plus (A B : Block d e) : Block d e where
  H U V S T := A.H U V S T + B.H U V S T
  f u v := A.f u v + B.f u v
  eq U V S T x y u v hu hv := by
    rw [add_R,A.eq _ _ _ _ _ _ _ _ hu hv,B.eq _ _ _ _ _ _ _ _ hu hv,mul_add]

instance : Add (Block d e) := ⟨plus⟩
theorem sum_val (A B : Block d e) (u v : ℝ) : (A+B).f u v = A.f u v+B.f u v := rfl
theorem atom_val (a i j : ℕ) (hi : i ≤ d) (hj : j ≤ e) (u v : ℝ) :
    (atom d e a i j hi hj).f u v = a*u^i*v^j := rfl

def poly (P Q : Block d e) (u v : ℝ) := Q.f u v - P.f u v
theorem wt (P Q : Block d e) : Witness P.H Q.H (poly P Q) d e := by
  intro U V S T x y u v hu hv
  rw [P.eq _ _ _ _ _ _ _ _ hu hv,Q.eq _ _ _ _ _ _ _ _ hu hv,poly,mul_sub]

theorem continuous (P : Block d e) : Continuous (Function.uncurry P.f) := by
  have h : ∀ x y, (P.H X (C 1) Y (C 1)).R x y = P.f x y := by
    intro x y
    simpa using P.eq X (C 1) Y (C 1) x y x y (by simp) (by simp)
  obtain ⟨ι,s,a,i,j,_,_,hr⟩ := (P.H X (C 1) Y (C 1)).ok
  have he : Function.uncurry P.f =
      fun z : ℝ × ℝ => ∑ t ∈ s, (a t:ℝ)*z.1^(i t)*z.2^(j t) :=
    funext fun z => (h z.1 z.2).symm.trans (hr z.1 z.2)
  rw [he]
  fun_prop

theorem unit (P Q : Block d e)
    (h : ∀ u ∈ Ico (0:ℝ) 1, ∀ v ∈ Ico (0:ℝ) 1, 0 ≤ poly P Q u v)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ poly P Q u v :=
  on_unit (fun _ => (Q.continuous.sub P.continuous).comp (continuous_id.prodMk continuous_const))
    (fun _ => (Q.continuous.sub P.continuous).comp (continuous_const.prodMk continuous_id)) h hu hv

end Block
end BoundaryArea.Packed
end
