import BoundaryArea.ChordFields

/-! 沿任意 C¹ 场作二次坐标变分。速度在时间方向只求导一次，能量密度在变分参数方向求导两次。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

def parab (x y z : E) (a : ℝ) := x + a • y + (a^2/2) • z

theorem parab_zero (x y z : E) : parab x y z 0 = x := by simp [parab]

theorem parab_rate (x y z : E) (a : ℝ) :
    HasDerivAt (parab x y z) (y + a • z) a := by
  have h := ((hasDerivAt_id' a).smul_const y).const_add x
  have h' := (((hasDerivAt_id' a).pow 2).div_const 2).smul_const z
  convert h.add h' using 1
  simp

theorem parab_initial (x y z : E) : HasDerivAt (parab x y z) y 0 := by
  simpa only [zero_smul,add_zero] using parab_rate x y z 0

def bendA (g : E → Form E) (x y : E) : E := - gamma g x y y

def bendB (g : E → Form E) (x v y w : E) : E :=
  -(fderiv ℝ (gamma g) x v y y + gamma g x w y + gamma g x y w)

def bendPos (g : E → Form E) (x y : E) := parab x y (bendA g x y)
def bendVel (g : E → Form E) (x v y w : E) := parab v w (bendB g x v y w)

def bendValue (g : E → Form E) (x v y w : E) (a : ℝ) : ℝ :=
  (1 + g (bendPos g x y a) (bendVel g x v y w a) (bendVel g x v y w a))/2

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E] {c Y : ℝ → E} {v w : E} {t : ℝ} {S : Set ℝ}

theorem bendA_rate (h : MetricAt g (c t)) (hc : HasDerivWithinAt c v S t)
    (hy : HasDerivWithinAt Y w S t) :
    HasDerivWithinAt (fun s => bendA g (c s) (Y s)) (bendB g (c t) v (Y t) w) S t := by
  have hg := (h.regular.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h₁ := ((hg.clm_apply hy).clm_apply hy).neg
  simp only [ContinuousLinearMap.add_apply] at h₁
  exact h₁

theorem bendPos_rate (h : MetricAt g (c t)) (hc : HasDerivWithinAt c v S t)
    (hy : HasDerivWithinAt Y w S t) (a : ℝ) :
    HasDerivWithinAt (fun s => bendPos g (c s) (Y s) a)
      (bendVel g (c t) v (Y t) w a) S t :=
  (hc.add (hy.const_smul a)).add ((bendA_rate h hc hy).const_smul (a^2/2))

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

theorem bend_accel (h : MetricAt g x) (v y w : E) :
    let A := bendA g x y
    let B := bendB g x v y w
    let U := fun a : ℝ => w + a • B +
      gamma g (bendPos g x y a) (y + a • A) (bendVel g x v y w a)
    HasDerivAt U (tensor g x y v y - gamma g x y (w + gamma g x y v)) 0 := by
  intro A B U
  have hreg : HasFDerivAt (gamma g) (fderiv ℝ (gamma g) x) x := (h.regular.differentiableAt le_rfl).hasFDerivAt
  have hh : HasDerivAt (parab x y A) y 0 := parab_initial x y A
  have hg : HasDerivAt (gamma g ∘ parab x y A) (fderiv ℝ (gamma g) x y) 0 := by
    have hreg' : HasFDerivAt (gamma g) (fderiv ℝ (gamma g) x) (parab x y A 0) := by
      rw [parab_zero]
      exact hreg
    exact HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (l:=gamma g) (f:=parab x y A)
      (F:=E) (E:=Symbols E) 0 hreg' hh
  have h₁ := ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add y
  have h₂ := ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add w
  have h₃ := h₂.add ((hg.clm_apply h₁).clm_apply (parab_initial v w B))
  simp only [ContinuousLinearMap.add_apply,one_smul,zero_smul,add_zero,
    Function.comp_apply,parab_zero] at h₃
  convert h₃ using 1
  unfold B A bendB bendA tensor
  rw [curvature_eq,h.Bsym y v y,h.symm v y,h.symm w y,h.symm v (gamma g x y y)]
  simp only [map_add,map_neg,ContinuousLinearMap.neg_apply]
  abel

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

def bendU (g : E → Form E) (x v y w : E) (a : ℝ) := w + a • bendB g x v y w +
  gamma g (bendPos g x y a) (y + a • bendA g x y) (bendVel g x v y w a)

theorem bend_first (v y w : E) {a : ℝ} (h : MetricAt g (bendPos g x y a)) :
    HasDerivAt (bendValue g x v y w)
      (g (bendPos g x y a) (bendU g x v y w a) (bendVel g x v y w a)) a := by
  have hc : HasDerivAt (bendPos g x y) (y + a • bendA g x y) a := parab_rate x y (bendA g x y) a
  have hv := parab_rate v w (bendB g x v y w) a
  have he := metric_along h hc.differentiableAt hv.differentiableAt hv.differentiableAt
  rw [covD_value hc hv,h.pos.symm (parab v w _ a)] at he
  convert (he.const_add 1).div_const 2 using 1
  unfold bendU bendVel
  ring

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

variable [FiniteDimensional ℝ E]

theorem bend_second (h : MetricAt g x) (v y w : E) :
    HasDerivAt (deriv (bendValue g x v y w))
      (g x (w + gamma g x v y) (w + gamma g x v y) - g x (tensor g x y v v) y) 0 := by
  have hc : HasDerivAt (bendPos g x y) y 0 := parab_initial _ _ _
  have hv : HasDerivAt (bendVel g x v y w) w 0 := parab_initial _ _ _
  have hu : HasDerivAt (bendU g x v y w)
      (tensor g x y v y - gamma g x y (w + gamma g x y v)) 0 := bend_accel h v y w
  have hx : bendPos g x y 0 = x := parab_zero _ _ _
  have hh : MetricAt g (bendPos g x y 0) := by rw [hx]; exact h
  have he := metric_along hh hc.differentiableAt hu.differentiableAt hv.differentiableAt
  have hz : bendU g x v y w 0 = w + gamma g x y v := by
    simp only [bendU,zero_smul,add_zero,hx,bendVel,parab_zero]
  rw [covD_value hc hu,covD_value hc hv,hx,hz,sub_add_cancel,
    show bendVel g x v y w 0 = v from parab_zero _ _ _,h.symm y v] at he
  have hk := h.tensor_skew y v y v
  rw [h.pos.symm y] at hk
  have hval : deriv (bendValue g x v y w) =ᶠ[𝓝 0] fun a =>
      g (bendPos g x y a) (bendU g x v y w a) (bendVel g x v y w a) := by
    filter_upwards [hc.continuousAt.eventually hh.eventually] with a ha
    exact (bend_first v y w ha).deriv
  convert he.congr_of_eventuallyEq hval using 1
  linarith only [hk]

end BoundaryArea.LC
end
