import Eight.FlatRange

/-! 在紧支撑检验函数上，两次分部积分给出精确的二阶估计。 -/
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

def dot (f g : E → ℝ) := ∫ x, f x * g x
def q (f : E → ℝ) := dot f f

variable {f g : E → ℝ}

theorem q_pos (f : E → ℝ) : 0 ≤ q f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem Test.q_sq (h : Test f) : q f = ‖h.mp.toLp f‖^2 := by
  rw [energy]; simp only [q,dot,pow_two]

theorem dot_flip (f g : E → ℝ) : dot f g = dot g f := by
  simp only [dot,mul_comm]

theorem Test.parts (h : Test f) (k : Test g) (v : E) :
    dot (D v f) g = -dot f (D v g) := by
  have hh := h.prod k
  have hz := integral_partial_zero (μ:=volume) (hh.sm.of_le (by simp)) hh.supp v
  rw [eq_neg_iff_add_eq_zero,dot,dot,← integral_add ((h.dir v).prod k).int (h.prod (k.dir v)).int]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hz
  change D v f x * g x + f x * D v g x = fderiv ℝ (f*g) x v
  rw [((h.diff x).hasFDerivAt.mul (k.diff x).hasFDerivAt).fderiv]
  simp [D,mul_comm,add_comm]

theorem Test.move (h : Test f) (k : Test g) (W : J → E) (L : ℝ) :
    dot (P W L f) g = L*dot f g + ∑ i, dot (D (W i) f) (D (W i) g) := by
  let Z := fun i x => D (W i) (D (W i) f) x * g x
  have hi (i : J) : Integrable (Z i) volume := (((h.dir _).dir _).prod k).int
  have hh (i : J) : (∫ x, Z i x) = -dot (D (W i) f) (D (W i) g) :=
    (h.dir _).parts k _
  calc
    _ = ∫ x, L*(f x*g x) - ∑ i, Z i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [P,Z,← Finset.sum_mul]; ring
    _ = _ := by
      rw [integral_sub ((h.prod k).int.const_mul _) (integrable_finset_sum _ fun i _ => hi i),
        integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
      simp only [hh,Finset.sum_neg_distrib,sub_neg_eq_add,dot]

theorem Test.pdir (h : Test f) (W : J → E) (L : ℝ) (v : E) :
    D v (P W L f) = P W L (D v f) := by
  let F := fun i => D (W i) (D (W i) f)
  have hs (s : Finset J) : D v (fun t => ∑ i ∈ s, F i t) = fun t => ∑ i ∈ s, D v (F i) t := by
    induction s using Finset.induction_on with
    | empty => funext x; simp [D]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have ht (j : J) : Test (F j) := (h.dir _).dir _
      rw [(ht i).D_add (test_sum s ht),ih]
  have hp : P W L f = fun x => L*f x + (-1) * ∑ i, F i x := by
    funext x; simp only [P,F]; ring
  have ht : Test (fun x => ∑ i, F i x) := test_sum _ (fun i => (h.dir _).dir _)
  rw [hp,(h.scale _).D_add (ht.scale _),ht.D_scale,h.D_scale,hs]
  funext x
  simp only [P,neg_one_mul,← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [(h.dir (W i)).swap]
  exact congrArg (fun t => D (W i) t x) (funext (h.swap v (W i)))

end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

variable {f : E → ℝ}

def Jet (W : J → E) (L : ℝ) (f : E → ℝ) (x : E) :=
  (L*f x)^2 + ∑ i, (2*L*(D (W i) f x)^2 + ∑ j, (D (W j) (D (W i) f) x)^2)

theorem jet_nonneg {L : ℝ} (hl : 0 ≤ L) (W : J → E) (f : E → ℝ) (x : E) :
    0 ≤ Jet W L f x := by unfold Jet; positivity

theorem Test.sq (h : Test f) : Test (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.prod h

theorem Test.jet (h : Test f) (W : J → E) (L : ℝ) : Test (Jet W L f) :=
  (h.scale L).sq.plus (test_sum _ fun i => ((h.dir (W i)).sq.scale (2*L)).plus
    (test_sum _ fun j => ((h.dir (W i)).dir (W j)).sq))

theorem Test.energy_formula (h : Test f) (W : J → E) (L : ℝ) :
    (∫ x, Jet W L f x) = q (P W L f) := by
  have h₁ : (∫ x, (L*f x)^2) = L^2*q f := by
    simp only [mul_pow,integral_const_mul]; simp only [q,dot,pow_two]
  let A := fun i x => 2*L*(D (W i) f x)^2 + ∑ j, (D (W j) (D (W i) f) x)^2
  let H := fun i => (h.dir (W i))
  have ht (i : J) : Test (A i) :=
    ((H i).sq.scale _).plus (test_sum _ fun j => ((H i).dir _).sq)
  have hi (i : J) : (∫ x, A i x) = L*q (D (W i) f) +
      dot (D (W i) f) (D (W i) (P W L f)) := by
    unfold A
    rw [integral_add ((H i).sq.scale _).int (integrable_finset_sum _
      fun j _ => ((H i).dir (W j)).sq.int),integral_const_mul,
      integral_finset_sum _ (fun j _ => ((H i).dir (W j)).sq.int),h.pdir,dot_flip,
      (H i).move (H i)]
    simp only [q,dot,pow_two]
    ring
  change (∫ x, (L*f x)^2 + ∑ i, A i x) = dot (P W L f) (P W L f)
  rw [integral_add (h.scale L).sq.int (integrable_finset_sum _ fun i _ => (ht i).int),
    integral_finset_sum _ (fun i _ => (ht i).int), h₁,h.move (h.op W L),
    dot_flip f, h.move h]
  simp only [hi,Finset.sum_add_distrib,← Finset.mul_sum,q]
  ring

end BoundaryArea.Flat
end
