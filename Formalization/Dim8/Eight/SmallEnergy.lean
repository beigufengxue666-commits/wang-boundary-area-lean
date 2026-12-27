import Eight.ResolventDense

/-! 与齐次拉普拉斯像正交的 L² 元素，可用梯度能量任意小的光滑势函数作 L² 逼近。 -/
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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

theorem energy_dom {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b e : X → ℝ} {L : ℝ} (hL : 1 ≤ L) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (_he : Integrable e μ) (hp : 0 ≤ᵐ[μ] e) (h : (∫ x, a x*b x ∂μ) = -(∫ x, e x ∂μ)) :
    sq μ a + (∫ x, e x ∂μ) ≤ sq μ (fun x => L*a x-b x) := by
  have h₁ := ha.integrable_sq.const_mul (L^2)
  have h₂ : Integrable (fun x => a x*b x) μ := ha.integrable_mul hb
  have h₃ := h₂.const_mul (2*L)
  have hh : sq μ (fun x => L*a x-b x) =
      L^2*sq μ a - 2*L*(∫ x, a x*b x ∂μ) + sq μ b := by
    have hk (x : X) : (L*a x-b x)^2 = L^2*a x^2-2*L*(a x*b x)+b x^2 := by ring
    simp only [sq,hk]
    erw [integral_add (h₁.sub h₃) hb.integrable_sq,integral_sub h₁ h₃,
      integral_const_mul,integral_const_mul]
  rw [hh,h]
  nlinarith only [sq_nonneg' μ b,
    mul_nonneg (show 0 ≤ L^2-1 by nlinarith) (sq_nonneg' μ a),
    mul_nonneg (show 0 ≤ 2*L-1 by linarith) (integral_nonneg_of_ae hp)]

end BoundaryArea.Flat
end

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core83Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable [Nonempty ((I8).boundary M)]

variable [IsManifold I8 ∞ M]
variable {y : Sq (physical M)}

def Ann (hc : (height8.boundaryForm M).lower 1) (y : Sq (physical M)) : Prop :=
  ∀ z ∈ Problem.image hc (physical_inside (M:=M)), (∫ x, y x*z x ∂physical M) = 0

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M] [CompactSpace M]
    [Nonempty ((I8).boundary M)] [IsManifold I8 ∞ M] in
theorem speed_pos (u : Potential M) (hi : x ∈ (I8).interior M) : 0 ≤ speed u x := by
  by_cases hv : gradCenter u x = 0
  · simp only [speed,hv,map_zero,le_refl]
  exact ((interiorMetric I8 hi).pos.pos _ hv).le

theorem shifted_parts (hy : Ann hc y) (hu : Homogeneous hc u) :
    MemLp (fun x => u.val x-y x) 2 (physical M) ∧ Integrable (speed u) (physical M) ∧
    Integrable (fun x => (u.val x-y x)*lap u.val x) (physical M) ∧
    (∫ x, (u.val x-y x)*lap u.val x ∂physical M) =
      -(∫ x, speed u x ∂physical M) := by
  haveI : IsFiniteMeasure (physical M) := physical_finite
  obtain ⟨ht,_,hi⟩ := test_integral (energy_local hc u)
  have h₀ (b : B) : normalAt hc u b = 0 := (hu b).eq_of_nhdsWithin (height8.zero_height b)
  simp only [h₀,mul_zero,integral_zero] at hi
  have hl := lap_mem hc (physical_inside (M:=M)) u
  let z := hl.toLp (lap u.val)
  have hz : z ∈ Problem.image hc (physical_inside (M:=M)) := ⟨u,hu,hl.coeFn_toLp.symm⟩
  have h₁ : (∫ x, y x * lap u.val x ∂physical M) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hy z hz)
    filter_upwards [hl.coeFn_toLp] with x hx
    rw [show z x = _ from hx]
  have hv : MemLp u.val 2 (physical M) :=
    (continuous_value hc u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun x => u.val x * lap u.val x) (physical M) := hv.integrable_mul hl
  have hs : Integrable (speed u) (physical M) := by
    simpa only [Pi.sub_def,totalEnergy,add_sub_cancel_left] using ht.sub hk
  have hm : MemLp (fun x => u.val x-y x) 2 (physical M) := hv.sub (Lp.memLp y)
  refine ⟨hm,hs,hm.integrable_mul hl,?_⟩
  unfold totalEnergy at hi
  rw [integral_add hk hs] at hi
  simp only [sub_mul]
  have hn : Integrable (fun x => y x * lap u.val x) (physical M) := (Lp.memLp y).integrable_mul hl
  rw [integral_sub hk hn,h₁,sub_zero]
  exact eq_neg_of_add_eq_zero_left hi
end Body


end BoundaryArea.Eight
end
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core85Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable [Nonempty ((I8).boundary M)]

variable [IsManifold I8 ∞ M]
variable {y : Sq (physical M)}

theorem small_energy (hy : Ann hc y) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Potential M, MemLp (fun x => u.val x - y x) 2 (physical M) ∧
      Integrable (speed u) (physical M) ∧
      sq (physical M) (fun x => u.val x-y x) + (∫ x, speed u x ∂physical M) < ε := by
  obtain ⟨L,hL,hd⟩ := ((eventually_ge_atTop (1:ℝ)).and (resolvent_dense hc)).exists
  let v : Sq (physical M) := L • y
  obtain ⟨w,hw,he⟩ := Metric.mem_closure_iff.mp (hd v) _ (Real.sqrt_pos.mpr hε)
  obtain ⟨u,hu,hw⟩ := hw
  obtain ⟨ha,hb,_,hk⟩ := shifted_parts hc hy hu
  refine ⟨u,ha,hb,?_⟩
  haveI : IsFiniteMeasure (physical M) := physical_finite
  have hm := lap_mem hc (physical_inside (M:=M)) u
  have hp : 0 ≤ᵐ[physical M] speed u :=
    (physical_inside (M:=M)).mono fun _ hx => speed_pos u hx
  refine (energy_dom hL ha hm hb hp hk).trans_lt ?_
  have h : (fun x => L * (u.val x-y x)-lap u.val x) =ᵐ[physical M] ⇑(w-v) := by
    filter_upwards [hw,Lp.coeFn_sub w v,Lp.coeFn_smul L y] with x h₁ h₂ h₃
    simp only [h₂,Pi.sub_apply,h₁,show v x = L*y x from h₃,residual]
    ring
  rw [sq_congr h,sq_lp',← dist_eq_norm,dist_comm]
  nlinarith only [he,dist_nonneg (x:=v) (y:=w),Real.sq_sqrt hε.le]
end Body


end BoundaryArea.Eight
end
