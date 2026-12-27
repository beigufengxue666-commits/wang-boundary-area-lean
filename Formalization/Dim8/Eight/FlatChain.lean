import Eight.FlatEnergy
import Eight.SurfaceIntegral

/-! 在非正交的半空间图中计算带截断的复合函数的拉普拉斯。归一化映射在中心点将二阶系数化为单位阵。 -/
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

def part (B : E → E) (i : J) (x : E) := coord.a i (B x)
def ell (g : E → Form E) (a : E → ℝ) := divAt coord (gamma g) (grad g a)
def cross (g : E → Form E) (a b : E → ℝ) (x : E) :=
  fderiv ℝ a x (grad g b x)

theorem part_reg (h : ContDiffAt ℝ 3 B z) (i : J) : ContDiffAt ℝ 3 (part B i) z :=
  (coord.a i).contDiff.contDiffAt.comp z h

theorem part_deriv (h : DifferentiableAt ℝ B z) (i : J) (v : E) :
    fderiv ℝ (part B i) z v = coord.a i (fderiv ℝ B z v) := by
  unfold part; rw [(linear_after (coord.a i) h).fderiv]
  rfl

theorem chain (h : DifferentiableAt ℝ B z) (hf : DifferentiableAt ℝ f (B z)) (v : E) :
    fderiv ℝ (f ∘ B) z v =
      ∑ i, D (coord.e i) f (B z) * fderiv ℝ (part B i) z v := by
  rw [(hf.hasFDerivAt.comp z h.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← coord.expand (fderiv ℝ B z v)]
  simp only [map_sum,map_smul,smul_eq_mul,part_deriv h,D,mul_comm]

theorem grad_chain (h : DifferentiableAt ℝ B z) (hf : DifferentiableAt ℝ f (B z)) :
    grad g (f ∘ B) z = ∑ i, D (coord.e i) f (B z) • grad g (part B i) z := by
  have he : fderiv ℝ (f ∘ B) z = ∑ i, D (coord.e i) f (B z) • fderiv ℝ (part B i) z := by
    ext v
    rw [chain h hf]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  simp only [grad,he,map_sum,map_smul]

theorem cross_comm (hg : MetricAt g z) (a b : E → ℝ) :
    cross g a b z = cross g b a z := by
  unfold cross
  rw [← grad_eq hg.pos,← grad_eq hg.pos,hg.pos.symm]

theorem cross_cont (hg : MetricAt g z) (ha : ContDiffAt ℝ 3 a z)
    (hf : ContDiffAt ℝ 3 f z) : ContinuousAt (cross g a f) z :=
  (ha.fderiv_right (m:=2) (by norm_num)).continuousAt.clm_apply (grad_regular hg hf).continuousAt

theorem div_congr {X Y : E → E} (h : X =ᶠ[𝓝 z] Y) :
    divAt coord (gamma g) X z = divAt coord (gamma g) Y z := by
  unfold divAt field
  rw [h.eq_of_nhds,h.fderiv_eq]

theorem div_sum {X : J → E → E} (h : ∀ i, DifferentiableAt ℝ (X i) z) :
    divAt coord (gamma g) (fun t => ∑ i, X i t) z =
      ∑ i, divAt coord (gamma g) (X i) z := by
  unfold divAt field Neumann.nabla
  rw [fderiv_fun_sum (fun i _ => h i)]
  simp only [map_sum,map_add,Finset.sum_add_distrib]

theorem div_add {X Y : E → E} (h : DifferentiableAt ℝ X z) (k : DifferentiableAt ℝ Y z) :
    divAt coord (gamma g) (fun t => X t + Y t) z =
      divAt coord (gamma g) X z + divAt coord (gamma g) Y z := by
  unfold divAt field Neumann.nabla
  rw [(h.hasFDerivAt.fun_add k.hasFDerivAt).fderiv]
  simp only [map_add]
  ring

theorem ell_mul (hg : MetricAt g z) (ha : ContDiffAt ℝ 3 a z) (hf : ContDiffAt ℝ 3 f z) :
    ell g (fun x => a x * f x) z = a z*ell g f z + f z*ell g a z + 2*cross g f a z := by
  have he : grad g (fun x => a x*f x) =ᶠ[𝓝 z]
      fun x => a x • grad g f x + f x • grad g a x := by
    filter_upwards [ha.eventually (by simp),hf.eventually (by simp)] with x h k
    have he := (h.differentiableAt (by norm_num)).hasFDerivAt.mul
      (k.differentiableAt (by norm_num)).hasFDerivAt
    change grad g (a*f) x = _
    unfold grad
    rw [he.fderiv,map_add,map_smul,map_smul]
  have h₁ := ha.differentiableAt (by norm_num)
  have h₂ := hf.differentiableAt (by norm_num)
  have h₃ := (grad_regular hg ha).differentiableAt (by norm_num)
  have h₄ := (grad_regular hg hf).differentiableAt (by norm_num)
  unfold ell
  rw [div_congr he,div_add (X:=fun x => a x • grad g f x) (Y:=fun x => f x • grad g a x) (h₁.smul h₄) (h₂.smul h₃),tr_div_smul coord h₁ h₄,
    tr_div_smul coord h₂ h₃]
  unfold cross
  have hh := cross_comm hg a f
  unfold cross at hh
  rw [hh];ring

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

def second (g : E → Form E) (B : E → E) (x : E) (i j : J) :=
  cross g (part B j) (part B i) x

def first (g : E → Form E) (B : E → E) (a : E → ℝ) (x : E) (i : J) :=
  a x * ell g (part B i) x + 2*cross g (part B i) a x

theorem ell_chain (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z) (hf : Test f) :
    ell g (f ∘ B) z = ∑ i, (D (coord.e i) f (B z) * ell g (part B i) z +
      ∑ j, D (coord.e j) (D (coord.e i) f) (B z) * second g B z i j) := by
  let A := fun i => D (coord.e i) f
  let X := fun i t => A i (B t) • grad g (part B i) t
  have h := hb.differentiableAt (by norm_num)
  have h₁ (i : J) : DifferentiableAt ℝ (A i ∘ B) z :=
    ((hf.dir _).diff _).comp z h
  have h₂ (i : J) : DifferentiableAt ℝ (grad g (part B i)) z :=
    (grad_regular hg (part_reg hb i)).differentiableAt (by norm_num)
  have he : grad g (f ∘ B) =ᶠ[𝓝 z] fun t => ∑ i, X i t := by
    filter_upwards [hb.eventually (by simp)] with t ht
    exact grad_chain (ht.differentiableAt (by norm_num)) (hf.diff _)
  rw [ell,div_congr he,div_sum (X:=X) (fun i => (h₁ i).smul (h₂ i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change divAt coord _ (fun t => (A i ∘ B) t • grad g (part B i) t) z = _
  rw [tr_div_smul coord (h₁ i) (h₂ i),chain h ((hf.dir (coord.e i)).diff _)]
  rfl

theorem ell_probe (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z) (hf : Test f)
    (ha : ContDiffAt ℝ 3 a z) :
    ell g (fun t => a t * f (B t)) z = f (B z) * ell g a z +
      ∑ i, (D (coord.e i) f (B z) * first g B a z i +
        ∑ j, D (coord.e j) (D (coord.e i) f) (B z) * (a z * second g B z i j)) := by
  have k : ContDiffAt ℝ 3 (f ∘ B) z := (hf.sm.contDiffAt.of_le ENat.LEInfty.out).comp z hb
  change ell g (fun x => a x * (f ∘ B) x) z = _
  rw [ell_mul hg ha k,ell_chain hg hb hf]
  have e : cross g (f ∘ B) a z =
      ∑ i, D (coord.e i) f (B z) * cross g (part B i) a z :=
    chain (hb.differentiableAt (by norm_num)) (hf.diff _) _
  rw [e,Finset.mul_sum,Finset.mul_sum,add_right_comm,← Finset.sum_add_distrib,add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [first,mul_add,mul_add,Finset.mul_sum]
  have h (i j : J) :
      a z * (D (coord.e j) (D (coord.e i) f) (B z) * second g B z i j) =
       D (coord.e j) (D (coord.e i) f) (B z) * (a z * second g B z i j) := by ring
  simp only [h]
  ring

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

def Normalized (g : E → Form E) (B : E → E) (z : E) : Prop :=
  ∀ v w, inner ℝ (fderiv ℝ B z v) (fderiv ℝ B z w) = g z v w

theorem Normalized.inj (h : Normalized g B z) (hg : MetricAt g z) :
    Function.Injective (fderiv ℝ B z) := by
  intro v w hv
  by_contra hn
  have hp := hg.pos.pos _ (sub_ne_zero.mpr hn)
  rw [← h,map_sub,hv,sub_self,inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem Normalized.coord_grad (h : Normalized g B z) (hg : MetricAt g z)
    (hb : ContDiffAt ℝ 3 B z) (i : J) :
    fderiv ℝ B z (grad g (part B i) z) = coord.e i := by
  have hs : Function.Surjective (fderiv ℝ B z) :=
    (LinearMap.injective_iff_surjective (f:=(fderiv ℝ B z).toLinearMap)).mp (h.inj hg)
  apply ext_inner_right ℝ
  intro x
  obtain ⟨v,rfl⟩ := hs x
  rw [h,grad_eq hg.pos,part_deriv (hb.differentiableAt (by norm_num))]
  rfl

theorem Normalized.main (h : Normalized g B z) (hg : MetricAt g z)
    (hb : ContDiffAt ℝ 3 B z) (i j : J) :
    second g B z i j = if i = j then 1 else 0 := by
  rw [second,cross,part_deriv (hb.differentiableAt (by norm_num)),h.coord_grad hg hb]
  change inner ℝ (coord.e j) (coord.e i) = _
  rw [real_inner_comm]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 8) ℝ).orthonormal) i j

theorem second_cont (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z) (i j : J) :
    ContinuousAt (fun t => second g B t i j) z :=
  cross_cont hg (part_reg hb j) (part_reg hb i)

theorem ell_cont (hg : MetricAt g z) (ha : ContDiffAt ℝ 3 a z) :
    ContinuousAt (ell g a) z :=
  div_continuous hg ((grad_regular hg ha).of_le (by norm_num))

theorem first_cont (hg : MetricAt g z) (hb : ContDiffAt ℝ 3 B z) (ha : ContDiffAt ℝ 3 a z)
    (i : J) : ContinuousAt (fun t => first g B a t i) z :=
  (ha.continuousAt.mul (ell_cont hg (part_reg hb i))).add
    (continuousAt_const.mul (cross_cont hg (part_reg hb i) ha))

theorem small_main (h : Normalized g B z) (hg : MetricAt g z)
    (hb : ContDiffAt ℝ 3 B z) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝 z, ∀ i j, |second g B t i j - (if i = j then 1 else 0)| < η := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have hm := (second_cont hg hb i j).tendsto.eventually (ball_mem_nhds _ he)
  simpa only [mem_ball,Real.dist_eq,h.main hg hb] using hm

end BoundaryArea.Flat
end
