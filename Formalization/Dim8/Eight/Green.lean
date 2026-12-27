import Eight.KernelRegular

/-! 任意两个势函数之间的 Green 第二恒等式。 -/
attribute [local irreducible] Matrix.detRowAlternating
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
local instance greenTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M] [Nonempty ((I8).boundary M)]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

variable (hc : (height8.boundaryForm M).lower 1)
variable {v : Potential M} {F : E → ℝ}

def crossField (g : E → Form E) (f F : E → ℝ) (z : E) :=
  f z • grad g F z - F z • grad g f z

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
theorem cross_chart (h : Covers u p x g f) (k : Covers v p x g F)
    (hi : x ∈ (I8).interior M) :
    u.val x * lap v.val x - v.val x * lap u.val x =
      divAt coord (gamma g) (crossField g f F) (φ p x) := by
  let z := φ p x
  let X := fun t => f t • grad g F t
  let Y := fun t => F t • grad g f t
  have ha := h.smooth.differentiableAt (by norm_num)
  have hb := k.smooth.differentiableAt (by norm_num)
  have hc' := (grad_regular h.atPoint h.smooth).differentiableAt (by norm_num)
  have hd := (grad_regular k.atPoint k.smooth).differentiableAt (by norm_num)
  have hl : divAt coord (gamma g) (crossField g f F) z =
      divAt coord (gamma g) X z - divAt coord (gamma g) Y z := by
    have h₁ : DifferentiableAt ℝ X z := ha.smul hd
    have h₂ : DifferentiableAt ℝ Y z := hb.smul hc'
    have h₃ : fderiv ℝ (crossField g f F) z = fderiv ℝ X z - fderiv ℝ Y z :=
      (h₁.hasFDerivAt.fun_sub h₂.hasFDerivAt).fderiv
    simp only [divAt,field,Neumann.nabla,h₃,show crossField g f F z = X z - Y z from rfl,
      map_sub,map_add]
    ring
  unfold X Y z at hl
  rw [hl,tr_div_smul coord ha hd,tr_div_smul coord hb hc',chart_val h,chart_val k,
    ← k.div_move (covers_inside v hi),← h.div_move (covers_inside u hi),
    ← grad_eq h.atPoint.pos,← grad_eq h.atPoint.pos,h.atPoint.pos.symm (grad g f _) (grad g F _)]
  unfold lap
  ring

theorem green_local (u v : Potential M) :
    LocalTest (Test (physical M) id
      (fun x => u.val x * lap v.val x - v.val x * lap u.val x)
      (fun x => u.val x • gradCenter v x - v.val x • gradCenter u x)
      (fun x : B => u.val x * normalAt hc v x - v.val x * normalAt hc u x)) := by
  intro p
  have ho : ∃ g f F, Covers u p p g f ∧ Covers v p p g F := by
    by_cases hi : p ∈ (I8).interior M
    · exact ⟨_,_,_,covers_inside u hi,covers_inside v hi⟩
    let b : B := ⟨p,by rw [← ModelWithCorners.compl_interior]; exact hi⟩
    exact ⟨_,_,_,covers_wall hc u b,covers_wall hc v b⟩
  obtain ⟨g,f,F,hu,hv⟩ := ho
  refine ⟨{x | Covers u p x g f ∧ Covers v p x g F},hu.near.and hv.near,?_⟩
  intro a ha hs
  have hs' : ∀ x ∈ tsupport a, Covers u p x g f ∧ Covers v p x g F := fun _ hx => hs hx
  have ha₁ : Continuous (fun x : B => u.val x) := (continuous_value hc u).comp continuous_subtype_val
  have ha₂ : Continuous (fun x : B => v.val x) := (continuous_value hc v).comp continuous_subtype_val
  refine test_body hc (X:=crossField g f F) (ha.of_le ENat.LEInfty.out) (fun x hx => (hs' x hx).1) ?_
    (fun x hx hi => cross_chart (hs' x hx).1 (hs' x hx).2 hi) ?_
    ((ha₁.mul (normal_continuous hc v)).sub (ha₂.mul (normal_continuous hc u))) ?_
  · intro x hx
    obtain ⟨h,k⟩ := hs' x hx
    exact ((h.smooth.of_le (by norm_num)).smul
      ((grad_regular k.atPoint k.smooth).of_le (by norm_num))).sub
        ((k.smooth.of_le (by norm_num)).smul
          ((grad_regular h.atPoint h.smooth).of_le (by norm_num)))
  · intro x hx hi
    obtain ⟨h,k⟩ := hs' x hx
    rw [crossField,map_sub,map_smul,map_smul,chart_val h,chart_val k,
      ← h.grad_move (covers_inside u hi),← k.grad_move (covers_inside v hi)]
    rfl
  intro b hb
  obtain ⟨h,k⟩ := hs' b hb
  have hu' := covers_wall hc u b
  have hv' := covers_wall hc v b
  change u.val b * wallG hc b (φ (b:M) (b:M)) _ _ - v.val b * wallG hc b (φ (b:M) (b:M)) _ _ = _
  rw [h.outer_move hu',h.grad_move hu',k.grad_move hv',← h.pair hu',← h.pair hu',
    crossField,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,chart_val h,chart_val k]

variable [IsManifold I8 ∞ M]
theorem green (u v : Potential M) :
    (∫ x, u.val x * lap v.val x - v.val x * lap u.val x ∂physical M) =
      ∫ x : B, u.val x * normalAt hc v x - v.val x * normalAt hc u x ∂surface B :=
  (test_integral (green_local hc u v)).2.2

end Body


end BoundaryArea.Eight
end
/-! 保持边界值，构造齐次法向修正，利用 Green 公式消去边界条件。 -/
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
local instance greenApproxTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M] [Nonempty ((I8).boundary M)]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

variable (hc : (height8.boundaryForm M).lower 1)
variable [IsManifold I8 ∞ M]

omit [IsRiemannianManifold I8 M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
theorem small_corrector {F : M → ℝ} (hF : ContMDiff I8 𝓘(ℝ,ℝ) 3 F)
    (hp : Prescribed hc u F 0) (c : ℝ) :
    ∃ v : Potential M, Homogeneous hc v ∧ (∀ x : B, v.val x = u.val x) ∧
      ∀ x, |c * (v.val x - u.val x)| ≤ |F x| := by
  obtain ⟨r,hr,ht⟩ := trace_one (M:=M)
  let d := fun x => 1 + (c * r x)^2
  have hd (x) : 0 < d x := by unfold d; positivity
  have h₁ : ContMDiff I8 𝓘(ℝ,ℝ) 3 d := contMDiff_const.add
    (((contMDiff_const (c:=c)).mul hr).pow 2)
  have h₂ : ContMDiff I8 𝓘(ℝ,ℝ) 3 (fun x => F x / d x) :=
    hF.div₀ h₁ (fun x => (hd x).ne')
  obtain ⟨w,hw⟩ := extend_potential (h₂.mul hr)
  have hh (x : B) : TraceAt w.val x (F x - 0) := by
    have h₃ := (ht x).mul h₂
    rw [hw]
    simpa [d, (ht x).1] using h₃
  have hw' := trace_prescribed hc hh
  refine ⟨combine 1 (-1) u w,?_,?_,?_⟩
  · intro x
    filter_upwards [(normal_combine hc 1 (-1) u w x).filter_mono nhdsWithin_le_nhds,hp x,hw' x]
      with y he hy hz
    rw [he,hy,hz,one_mul,neg_one_mul,add_neg_cancel]
  · intro x
    change 1 * u.val x + (-1) * w.val x = _
    rw [(hh x).1,mul_zero,add_zero,one_mul]
  intro x
  have ha : |c * r x| ≤ d x := by
    unfold d
    nlinarith [sq_nonneg (|c*r x|-1),sq_abs (c*r x)]
  change |c * (1 * u.val x + (-1) * w.val x - u.val x)| ≤ _
  rw [hw,Pi.mul_apply,show c * (1 * u.val x + (-1) * (F x / d x * r x) - u.val x) =
      -(F x * (c*r x) / d x) by ring,abs_neg,abs_div,abs_mul,abs_of_pos (hd x)]
  exact (div_le_iff₀ (hd x)).mpr (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

omit [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)] in
include hc in
theorem paired_integrable (u v : Potential M) :
    Integrable (fun x => u.val x * lap v.val x) (physical M) := by
  haveI : IsFiniteMeasure (physical M) := physical_finite
  have hu : MemLp u.val 2 (physical M) :=
    (continuous_value hc u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hu.integrable_mul (lap_mem hc physical_inside v)

theorem energy_bound {F : M → ℝ} (hF : ContMDiff I8 𝓘(ℝ,ℝ) 3 F)
    (hp : Prescribed hc u F 0) {y : Sq (physical M)}
    (he : ∀ᵐ x ∂physical M, y x = u.val x)
    (hy : ∀ z ∈ Problem.image hc (physical_inside (M:=M)),
        (∫ x, y x*z x ∂physical M) = 0) (c : ℝ) :
    ‖c * (∫ x, speed u x ∂physical M)‖ ≤ ∫ x, |F x * lap u.val x| ∂physical M := by
  haveI : IsFiniteMeasure (physical M) := physical_finite
  obtain ⟨v,hn,hb,hs⟩ := small_corrector hc hF hp c
  have hl := lap_mem hc physical_inside v
  let z := hl.toLp (lap v.val)
  have hz : z ∈ Problem.image hc (physical_inside (M:=M)) := ⟨v,hn,hl.coeFn_toLp.symm⟩
  have h₁ : (∫ x, u.val x * lap v.val x ∂physical M) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hy z hz)
    filter_upwards [he,hl.coeFn_toLp] with x hx hx'
    dsimp only [z]
    rw [hx,hx']
  have h₀ (b : B) : normalAt hc v b = 0 :=
    (hn b).eq_of_nhdsWithin (height8.zero_height b)
  have hg := green hc u v
  simp only [h₀,hb,mul_zero,zero_sub,integral_neg] at hg
  rw [integral_sub (paired_integrable hc u v) (paired_integrable hc v u),h₁,
    zero_sub,neg_inj] at hg
  obtain ⟨ht,_,hi⟩ := test_integral (energy_local hc u)
  have hk := paired_integrable hc u u
  have hsp : Integrable (speed u) (physical M) := by
    simpa only [Pi.sub_def,totalEnergy,add_sub_cancel_left] using ht.sub hk
  unfold totalEnergy at hi
  rw [integral_add hk hsp,← hg] at hi
  have hr : (∫ x, speed u x ∂physical M) =
      ∫ x, v.val x * lap u.val x - u.val x * lap u.val x ∂physical M := by
    rw [integral_sub (paired_integrable hc v u) hk,← hi,add_sub_cancel_left]
  rw [hr,← integral_const_mul]
  have hfm : MemLp F 2 (physical M) :=
    hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun x => |F x * lap u.val x|) (physical M) :=
    (hfm.integrable_mul (lap_mem hc physical_inside u)).abs
  refine norm_integral_le_of_norm_le hf (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,← sub_mul,← mul_assoc,abs_mul,abs_mul (F x)]
  exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)

theorem zero_gradient_smooth_data {F : M → ℝ} (hF : ContMDiff I8 𝓘(ℝ,ℝ) 3 F)
    (hp : Prescribed hc u F 0) {y : Sq (physical M)}
    (he : ∀ᵐ x ∂physical M, y x = u.val x)
    (hy : ∀ z ∈ Problem.image hc (physical_inside (M:=M)),
        (∫ x, y x*z x ∂physical M) = 0) :
    ∀ᵐ x ∂physical M, gradCenter u x = 0 := by
  have hq : (∫ x, speed u x ∂physical M) = 0 := by
    let K := ∫ x, |F x * lap u.val x| ∂physical M
    by_contra hn
    have h := energy_bound hc hF hp he hy ((K+1)/(∫ x, speed u x ∂physical M))
    rw [div_mul_cancel₀ _ hn,Real.norm_eq_abs] at h
    exact (lt_add_one K).not_ge ((le_abs_self _).trans h)
  have hsp : Integrable (speed u) (physical M) := by
    simpa only [Pi.sub_def,totalEnergy,add_sub_cancel_left] using
      (test_integral (energy_local hc u)).1.sub (paired_integrable hc u u)
  have hpos : 0 ≤ᵐ[physical M] speed u := by
    filter_upwards [physical_inside (M:=M)] with x hx
    change 0 ≤ speed u x
    by_cases hv : gradCenter u x = 0
    · simp only [speed,hv,map_zero,le_refl]
    exact ((interiorMetric I8 hx).pos.pos _ hv).le
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos hsp).mp hq
  filter_upwards [hzero,physical_inside (M:=M)] with x hz' hx
  by_contra hn'
  exact ((interiorMetric I8 hx).pos.pos _ hn').ne' hz'

end Body


end BoundaryArea.Eight
end
