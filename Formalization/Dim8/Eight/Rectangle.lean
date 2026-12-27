import Eight.Form

/-! 矩形上通过分式代换进行正系数检验。两个右端点以连续性补入。 -/
noncomputable section
namespace BoundaryArea.Packed
open Form Set
set_option maxHeartbeats 1200000

abbrev Hom := Form → Form → Form → Form → Form
def Witness (p q : Hom) (F : ℝ → ℝ → ℝ) (d e : ℕ) :=
  ∀ (U V S T : Form) (x y u v : ℝ), U.R x y = u * V.R x y → S.R x y = v * T.R x y →
    (q U V S T).R x y - (p U V S T).R x y = (V.R x y)^d * (T.R x y)^e * F u v

def box (p q : Hom) (a b c l m n : ℕ) :=
  let U := C a + C b * X
  let V := C c + C c * X
  let S := C l + C m * Y
  let T := C n + C n * Y
  check (p U V S T) (q U V S T)

theorem ratio {u a b c : ℝ} (hc : 0 < c) (h : a ≤ c*u) (h' : c*u < b) :
    ∃ x : ℝ, 0 ≤ x ∧ 0 < c+c*x ∧ a+b*x = u*(c+c*x) := by
  have hp : 0 < b-c*u := sub_pos.mpr h'
  let x := (c*u-a)/(b-c*u)
  have hn : 0 ≤ x := div_nonneg (sub_nonneg.mpr h) hp.le
  refine ⟨x,hn,by positivity,?_⟩
  unfold x
  field_simp
  ring

theorem on_box {p q : Hom} {F : ℝ → ℝ → ℝ} {d e a b c l m n : ℕ}
    (h : Witness p q F d e) (ok : box p q a b c l m n = true)
    (h₁ : 0 < (c:ℝ)) (h₂ : 0 < (n:ℝ)) {u v : ℝ}
    (hu : (a:ℝ) ≤ c*u) (hu' : c*u < b) (hv : (l:ℝ) ≤ n*v) (hv' : n*v < m) :
    0 ≤ F u v := by
  obtain ⟨x,hx,hp,h₀⟩ := ratio h₁ hu hu'
  obtain ⟨y,hy,hp',h₃⟩ := ratio h₂ hv hv'
  let U := C a + C b * X
  let V := C c + C c * X
  let S := C l + C m * Y
  let T := C n + C n * Y
  have hU : U.R x y = u * V.R x y := by simpa [U,V] using h₀
  have hS : S.R x y = v * T.R x y := by simpa [S,T] using h₃
  have hb : check (p U V S T) (q U V S T) = true := ok
  have hn := sub_nonneg.mpr (valid hb hx hy)
  rw [h U V S T x y u v hU hS] at hn
  have hV : 0 < V.R x y := by simpa [V] using hp
  have hT : 0 < T.R x y := by simpa [T] using hp'
  exact nonneg_of_mul_nonneg_right hn (by positivity)

theorem endpt {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ f x) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ f u := by
  apply closure_minimal (t:={x | 0 ≤ f x}) (s:=Ico (0:ℝ) 1)
    (fun x hx => h x hx) (isClosed_le continuous_const hf)
  rwa [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]

theorem on_unit {f : ℝ → ℝ → ℝ} (hf : ∀ v, Continuous fun u => f u v)
    (hg : ∀ u, Continuous (f u)) (h : ∀ u ∈ Ico (0:ℝ) 1, ∀ v ∈ Ico (0:ℝ) 1, 0 ≤ f u v)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ f u v :=
  endpt (hf v) (fun x hx => endpt (hg x) (h x hx) hv) hu

end BoundaryArea.Packed
end
