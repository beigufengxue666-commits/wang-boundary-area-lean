import Eight.FlatChain
import Eight.LocalEstimate

/-! 在截断支撑上统一控制变系数的误差。选坐标邻域控制主项，再增大参数控制低阶项。 -/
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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

def probe (a : E → ℝ) (B : E → E) (f : E → ℝ) := fun t => a t * f (B t)

def err (g : E → Form E) (a : E → ℝ) (B : E → E) (f : E → ℝ) (z : E) :=
  f (B z) * ell g a z + ∑ i, (D (coord.e i) f (B z) * first g B a z i +
    ∑ j, D (coord.e j) (D (coord.e i) f) (B z) *
      (a z * (second g B z i j - (if i = j then 1 else 0))))

theorem error_eq (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z) (hf : Test f)
    (ha : ContDiffAt ℝ 3 a z) (L : ℝ) :
    L*probe a B f z - ell g (probe a B f) z =
      a z * P coord.e L f (B z) - err g a B f z := by
  unfold probe
  rw [ell_probe hg hb hf ha,P,err]
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  simp only [mul_comm _ (a z),Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem jet_dom {W : J → E} {L : ℝ} (hL : 0 ≤ L) (f : E → ℝ) (z : E) (i j : J) :
    (L*f z)^2 ≤ (rad W L f z)^2 ∧
    2*L*(D (W i) f z)^2 ≤ (rad W L f z)^2 ∧
    (D (W j) (D (W i) f) z)^2 ≤ (rad W L f z)^2 := by
  have h := Real.sq_sqrt (jet_nonneg hL W f z)
  rw [rad,h]
  let A := fun i j => (D (W j) (D (W i) f) z)^2
  let H := fun i => 2*L*(D (W i) f z)^2 + ∑ j, A i j
  have hh (i : J) : 0 ≤ H i := by unfold H A; positivity
  have hl : H i ≤ ∑ i, H i := Finset.single_le_sum (f:=H) (fun i _ => hh i) (Finset.mem_univ i)
  have hk : A i j ≤ ∑ j, A i j :=
    Finset.single_le_sum (f:=A i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have he : H i ≤ Jet W L f z := hl.trans (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hh j),
    (le_add_of_nonneg_right ((sq_nonneg _).trans hk)).trans he,
    (hk.trans (le_add_of_nonneg_left (by positivity))).trans he⟩

theorem jet_decay {W : J → E} {L t : ℝ} (ht : 1 ≤ t) (hL : t^2 ≤ L)
    (f : E → ℝ) (z : E) (i j : J) :
    t * |f z| ≤ rad W L f z ∧ t * |D (W i) f z| ≤ rad W L f z ∧
    |D (W j) (D (W i) f) z| ≤ rad W L f z := by
  have hl := (sq_nonneg _).trans hL
  have hr : 0 ≤ rad W L f z := Real.sqrt_nonneg _
  obtain ⟨h,k,m⟩ := jet_dom (W:=W) hl f z i j
  refine ⟨(mul_le_mul_of_nonneg_right (show t ≤ L by nlinarith) (abs_nonneg _)).trans
    (le_of_sq_le_sq ?_ hr), le_of_sq_le_sq ?_ hr, le_of_sq_le_sq ?_ hr⟩
  · rw [mul_pow,sq_abs,← mul_pow]; exact h
  · rw [mul_pow,sq_abs];exact (mul_le_mul_of_nonneg_right (show t^2 ≤ 2*L by linarith)
      (sq_nonneg _)).trans k
  rw [sq_abs]; exact m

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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

theorem sum_bound {F : J → ℝ} {t : ℝ} (h : ∀ i, |F i| ≤ t) :
    |∑ i, F i| ≤ 8*t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq ?_)
  simp

theorem err_alg {p u b η s : ℝ} {d l : J → ℝ} {w k : J → J → ℝ}
    (he : 0 < η) (hs : 0 < s) (hp : 0 ≤ p)
    (hb : |b| ≤ η/80*s*p) (hd : ∀ i, |d i*l i| ≤ η/80*s*p)
    (hw : ∀ i j, |w i j| ≤ p)
    (hk : ∀ i j, |k i j - (if i = j then 1 else 0)| < η/80) :
    |b+∑ i, (d i*l i + ∑ j, w i j * (u*(k i j - (if i = j then 1 else 0))))| ≤
      η * (|u|+s)*p := by
  have hj (i j : J) :
      |w i j * (u*(k i j - (if i = j then 1 else 0)))| ≤ p * (|u| * (η/80)) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hw i j) (mul_le_mul_of_nonneg_left (hk i j).le (abs_nonneg _))
      (by positivity) hp
  have h₁ := sum_bound (fun i => (abs_add_le _ _).trans
    (add_le_add (hd i) (sum_bound (hj i))))
  refine (abs_add_le _ _).trans ((add_le_add hb h₁).trans ?_)
  linarith only [show 0 ≤ η*s*p by positivity,show 0 ≤ η*|u| *p by positivity]

theorem error_control {L η s t : ℝ}
    (he : 0 < η) (hs : 0 < s) (ht : 1 ≤ t) (hL : t^2 ≤ L)
    (hz : |ell g a z| ≤ η/80*s*t)
    (hi : ∀ i, |first g B a z i| ≤ η/80*s*t)
    (hk : ∀ i j, |second g B z i j - (if i = j then 1 else 0)| < η/80) :
    |err g a B f z| ≤ η*(|a z|+s)*rad coord.e L f (B z) := by
  have h (i j : J) := jet_decay (W:=coord.e) ht hL f (B z) i j
  apply err_alg he hs (Real.sqrt_nonneg _) _ _ (fun i j => (h i j).2.2) hk
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans ?_
    rw [← mul_assoc,mul_comm |f (B z)|,mul_assoc,mul_comm |f (B z)|]
    exact mul_le_mul_of_nonneg_left (h 0 0).1 (by positivity)
  intro i
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm |D _ _ _|,mul_assoc,mul_comm |D _ _ _|]
  exact mul_le_mul_of_nonneg_left (h i 0).2.1 (by positivity)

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

open Eight Eight.Problem
variable {B : E → E} {a f : E → ℝ} {g : E → Form E} {z : E}

def Main (g : E → Form E) (B : E → E) (η : ℝ) (z : E) : Prop :=
  MetricAt g z ∧ ContDiffAt ℝ 3 B z ∧
  ∀ i j, |second g B z i j - (if i = j then 1 else 0)| < η/80

theorem main_near (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z)
    (h : Normalized g B z) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝 z, Main g B η t :=
  hg.eventually.and ((hb.eventually (by simp)).and (small_main h hg hb (by positivity)))

theorem uniform_lower {K : Set E} (hk : IsCompact K) (a : E → ℝ)
    (ha : ContinuousOn a K) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ K, |a z| ≤ d*t := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ha
  filter_upwards [(tendsto_id.const_mul_atTop hd).eventually (eventually_ge_atTop C)]
    with t ht z hz
  exact (show |a z| ≤ C by simpa using hC z hz).trans ht

theorem uniform_error {η s : ℝ} (he : 0 < η) (hs : 0 < s)
    {K : Set E} (hk : IsCompact K) (ha : ∀ z ∈ K, ContDiffAt ℝ 3 a z)
    (hh : ∀ z ∈ K, Main g B η z) :
    ∀ᶠ L in atTop, ∀ z ∈ K, ∀ f : E → ℝ,
      |err g a B f z| ≤ η*(|a z|+s)*rad coord.e L f (B z) := by
  have h₁ : ContinuousOn (ell g a) K := fun z hz =>
    (ell_cont (hh z hz).1 (ha z hz)).continuousWithinAt
  have h₂ (i : J) : ContinuousOn (fun z => first g B a z i) K :=
    fun z hz => (first_cont (hh z hz).1 (hh z hz).2.1 (ha z hz) i).continuousWithinAt
  have hd : 0 < η/80*s := by positivity
  have h₃ := uniform_lower hk _ h₁ hd
  have h₄ : ∀ᶠ t in atTop, ∀ i, ∀ z ∈ K, |first g B a z i| ≤ η/80*s*t :=
    eventually_all.mpr fun i => uniform_lower hk _ (h₂ i) hd
  obtain ⟨t,ht,h₅,h₆⟩ := ((eventually_ge_atTop (1:ℝ)).and (h₃.and h₄)).exists
  filter_upwards [eventually_ge_atTop (t^2)] with L hL x hx f
  exact error_control he hs ht hL (h₅ x hx) (fun i => h₆ i x hx) (hh x hx).2.2

theorem probe_regular (ha : ContDiffAt ℝ 3 a z) (hb : ContDiffAt ℝ 3 B z) (hf : Test f) :
    ContDiffAt ℝ 3 (probe a B f) z :=
  ha.mul ((hf.sm.contDiffAt.of_le ENat.LEInfty.out).comp z hb)

end BoundaryArea.Flat
end
