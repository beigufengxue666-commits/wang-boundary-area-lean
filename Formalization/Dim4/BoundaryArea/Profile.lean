import BoundaryArea.Taylor
import BoundaryArea.Tail

/-! # 从径向方程到角余项恒等式 -/
noncomputable section
open Set Filter Topology
namespace BoundaryArea.Odd

def weight (m : ℕ) (G P : ℝ → ℝ) (t : ℝ) :=
  t^(m-1) - m/2*t^2*G t + (1-t^2)/2 * (G t + t*P t)

def wp (m : ℕ) (G P : ℝ → ℝ) (t : ℝ) :=
  ((m : ℝ)-1)*t*G t - P t - t^(m-2)

def wpp (m : ℕ) (G P Q : ℝ → ℝ) (t : ℝ) :=
  ((m : ℝ)-1)*(G t + t*P t) - Q t - ((m : ℝ)-2)*t^(m-3)

/-- G, P, Q 依次对应 G 和它的前两阶导数。乘 t 后方程在 t=0 也有定义。 -/
structure Profile (m : ℕ) (G P Q g : ℝ → ℝ) : Prop where
  dim : m = 4 ∨ m = 6
  smooth : Twice G P Q
  ode : ∀ t ∈ I, t*(1-t^2)*Q t + (4-(4+m)*t^2)*P t - 4*m*t*G t = -2*m*t^(m-2)
  radial : ∀ t ∈ Ioc (0 : ℝ) 1, G t = t^(m-3)*g t ∧
    P t = ((m : ℝ)-3)*t^(m-4)*g t + t^(m-3)*deriv g t
  extension : Tail m (G 1) g

variable {G P Q g : ℝ → ℝ} {m : ℕ} {t z : ℝ}

namespace Profile
variable (f : Profile m G P Q g)

include f in
set_option maxHeartbeats 850000 in
theorem twice : Twice (weight m G P) (wp m G P) (wpp m G P Q) := by
  constructor
  · intro x hx
    have dG := f.smooth.d x hx
    have dP := f.smooth.dd x hx
    have id' := hasDerivAt_id' x
    have ds := id'.fun_pow 2
    have h₁ := (id'.fun_pow (m-1)).fun_sub ((ds.const_mul ((m : ℝ)/2)).fun_mul dG)
    have h₂ := ((ds.const_sub 1).div_const 2).fun_mul (dG.fun_add (id'.fun_mul dP))
    refine (h₁.fun_add h₂).congr_deriv ?_
    have ho := f.ode x hx
    unfold wp
    rcases f.dim with rfl | rfl <;> norm_num at ho ⊢ <;> linarith only [ho]
  · intro x hx
    have id' := hasDerivAt_id' x
    have d₁ := (id'.const_mul ((m : ℝ)-1)).fun_mul (f.smooth.d x hx)
    have d₂ := (d₁.fun_sub (f.smooth.dd x hx)).fun_sub (id'.fun_pow (m-2))
    refine d₂.congr_deriv ?_
    unfold wpp
    rcases f.dim with rfl | rfl <;> norm_num <;> ring

include f in
theorem ends : P 0 = 0 ∧ P 1 = 2-4*G 1 := by
  have h₀ := f.ode 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := f.ode 1 ⟨zero_le_one, le_rfl⟩
  rcases f.dim with rfl | rfl <;> norm_num at h₀ h₁ <;> constructor <;> linarith

end Profile

def L (m : ℕ) (G P Q : ℝ → ℝ) (t z : ℝ) :=
  t*G t + z/2*(G t-t*P t) + z^2*wp m G P t +
    z^3*W (weight m G P) (wp m G P) (wpp m G P Q) t z

set_option maxHeartbeats 1000000 in
theorem angular_identity (f : Profile m G P Q g) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : 0 < z) :
    z^2*(z*weight m G P z - E m g t z) = (t-z)^2 * L m G P Q t z := by
  have he := taylor (weight m G P) (wp m G P) (wpp m G P Q) t z
  rw [he]
  unfold L
  generalize W (weight m G P) (wp m G P) (wpp m G P Q) t z = w
  obtain ⟨hG,hP⟩ := f.radial t ht
  unfold weight wp E D
  rw [hG,hP]
  have h := ht.1
  rcases f.dim with rfl | rfl <;> norm_num <;> field_simp <;> ring

lemma endpoint_of_L (f : Profile m G P Q g) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : 0 < z)
    {c : ℝ} (h : c*z^2 ≤ L m G P Q t z) :
    E m g t z + c*(t-z)^2 ≤ z*weight m G P z := by
  apply le_of_mul_le_mul_left _ (pow_pos hz 2)
  linarith only [angular_identity f ht hz, mul_le_mul_of_nonneg_left h (sq_nonneg (t-z))]

end BoundaryArea.Odd
