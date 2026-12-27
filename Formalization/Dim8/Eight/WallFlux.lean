import Eight.Bochner

/-! 边界通量的正交分解。法向 N 取外向，C 表示沿切向的法向场协变导数。 -/
noncomputable section
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]

structure Adapted (G : Form E) (N : E) where
  e : Fin 7 → E
  unit : G N N = 1
  normal : ∀ i, G N (e i) = 0
  ortho : ∀ i, G (e i) (e i) = 1
  expand : ∀ u, G N u • N + ∑ i, G (e i) u • e i = u

namespace Adapted
variable {G : Form E} {N : E} (b : Adapted G N)

def full : Frame (Option (Fin 7)) E where
  e := fun j => j.elim N b.e
  a := fun j => G (j.elim N b.e)
  expand := by
    intro u
    rw [Fintype.sum_option]
    exact b.expand u

def tan (A : E →L[ℝ] E) := ∑ i, G (b.e i) (A (b.e i))

theorem split (p : Frame ι E) (S : E →L[ℝ] E) :
    p.tr S = G N (S N) + b.tan S := by
  rw [p.invariant b.full,Frame.value,Fintype.sum_option]
  rfl

theorem expand_tangent {V : E} (hv : G N V = 0) :
    ∑ i, G (b.e i) V • b.e i = V := by
  simpa only [hv,zero_smul,zero_add] using b.expand V

theorem mean_ge (C : E →L[ℝ] E)
    (hc : ∀ v, G N v = 0 → G v v ≤ G v (C v)) : 7 ≤ b.tan C := by
  have h : (∑ _ : Fin 7, (1:ℝ)) ≤ b.tan C := by
    apply Finset.sum_le_sum
    intro i _
    exact (b.ortho i).symm.le.trans (hc _ (b.normal i))
  simpa using h

theorem product (hg : Positive G) (S C W : E →L[ℝ] E)
    (d : E →L[ℝ] ℝ) (l : ℝ) (V : E) (hv : G N V = 0)
    (hw : ∀ v, G N v = 0 →
      W v = d v • V + l • (S v - d v • N - l • C v)) :
    b.tan W = d V + l * (b.tan S - l * b.tan C) := by
  have he : d V = ∑ i, d (b.e i) * G (b.e i) V := by
    conv_lhs => rw [← b.expand_tangent hv]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  unfold tan
  rw [he,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hw _ (b.normal i),map_add,map_smul,map_smul,map_sub,map_sub,map_smul,
    map_smul,hg.symm (b.e i) N,b.normal]
  simp only [smul_eq_mul,mul_zero,sub_zero]

set_option maxHeartbeats 750000 in
theorem wall_flux (p : Frame ι E) (hg : Positive G) (S C W : E →L[ℝ] E)
    (d : E →L[ℝ] ℝ) (l : ℝ) (X V : E)
    (hl : G N X = l) (hx : X = V + l • N)
    (hn : ∀ v, G N v = 0 → G N (C v) = 0)
    (hd : ∀ v, G N v = 0 → d v = G (C v) X + G N (S v))
    (hw : ∀ v, G N v = 0 →
      W v = d v • V + l • (S v - d v • N - l • C v)) :
    G N (flux p S X) - b.tan W =
      b.tan C * l^2 + G V (C V) - 2*d V := by
  have hv : G N V = 0 := by
    rw [hx,map_add,map_smul,smul_eq_mul,b.unit] at hl
    linarith
  have he := hd V hv
  rw [hx,map_add (G (C V)),map_smul,smul_eq_mul,hg.symm (C V) N,hn V hv,
    hg.symm (C V) V] at he
  rw [b.product hg S C W d l V hv hw,flux,map_sub,map_smul,smul_eq_mul,hl,
    b.split p S,hx,map_add S,map_smul S,map_add,map_smul,smul_eq_mul]
  rw [he]
  ring

theorem bound (p : Frame ι E) (hg : Positive G) (S C W : E →L[ℝ] E)
    (d : E →L[ℝ] ℝ) (l : ℝ) (X V U : E)
    (hl : G N X = l) (hx : X = V + l • N)
    (hn : ∀ v, G N v = 0 → G N (C v) = 0)
    (hd : ∀ v, G N v = 0 → d v = G (C v) X + G N (S v))
    (hw : ∀ v, G N v = 0 →
      W v = d v • V + l • (S v - d v • N - l • C v))
    (hu : ∀ v, G N v = 0 → d v = G U v)
    (hc : ∀ v, G N v = 0 → G v v ≤ G v (C v)) :
    7*l^2 - G U U ≤ G N (flux p S X) - b.tan W := by
  have hv : G N V = 0 := by
    rw [hx,map_add,map_smul,smul_eq_mul,b.unit] at hl
    linarith
  rw [b.wall_flux p hg S C W d l X V hl hx hn hd hw,hu V hv]
  have hi : 0 ≤ G (V-U) (V-U) := by
    by_cases he : V-U = 0
    · simp [he]
    exact (hg.pos _ he).le
  simp only [map_sub,sub_apply,hg.symm V U] at hi
  linarith only [hi,hc V hv,mul_le_mul_of_nonneg_right (b.mean_ge C hc) (sq_nonneg l)]

end Adapted
end BoundaryArea.Neumann
end
