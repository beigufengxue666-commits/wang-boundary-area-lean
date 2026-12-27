import Eight.Directions
import Eight.Cutoff
import Eight.Problem
import Eight.UpperTest

/-! ## Energy -/
/-! 用度量的逆升指标，然后减去法向分量以得到边界梯度。 -/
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
local instance enerTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Approx
open Fermi

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem smooth_energy {f : M → ℝ} (hf : ContMDiff I8 𝓘(ℝ,ℝ) ∞ f)
    (x : (I8).boundary M) : wallEnergy f x (energy f x) := by
  let φ := extChartAt I8 (x:M)
  let z := φ (x:M)
  let g := metricIn I8 (x:M)
  let S := {y | height8.h y = 0}
  let A := fderivWithin ℝ (f ∘ φ.symm) (range I8) z
  have hd : ContDiffWithinAt ℝ 1 (f ∘ φ.symm) (range I8) z :=
    (contMDiffAt_iff.mp ((hf.of_le (show 1 ≤ ∞ by exact ENat.LEInfty.out)) (x:M))).2
  have ha : HasFDerivWithinAt (f ∘ φ.symm) A S z := by
    apply (hd.differentiableWithinAt le_rfl).hasFDerivWithinAt.mono
    rw [height8.model]
    exact fun _ hy => (show height8.h _ = 0 from hy).ge
  let D := up g A z
  let N := up g height8.h z
  let V := D - (height8.h D / height8.h N) • N
  have hp : Positive (g z) := (positive_in I8 (x:M)).self_of_nhdsWithin (mem_range_self _)
  have hN : 0 < height8.h N := up_pos hp height8.nonzero
  have hv : wallEnergy f x (g z V V) := by
    refine ⟨A,V,ha,?_,?_,rfl⟩
    · change height8.h V = 0
      rw [show V = _ - _ from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hN.ne',sub_self]
    intro a h
    change A a = g z V a
    have hD : g z D = A := up_eq hp
    have hN' : g z N = height8.h := up_eq hp
    rw [show V = _ - _ from rfl,map_sub,map_smul,hD,hN',
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      show height8.h a = 0 from h,smul_zero,sub_zero]
  rw [energy_value f x hv]
  exact hv

end Approx

end BoundaryArea.Eight
end

/-! ## SmoothApprox -/
/-! 距离平方的光滑逼近。截断在环境八维流形上取，卷积只在七维壁面坐标上取。 -/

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
local instance stageTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Approx
open Weak
variable [IsManifold I8 ∞ M]


omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [IsManifold I8 ∞ M] in
theorem smooth_rate {F : M → ℝ} (hf : ContMDiff I8 𝓘(ℝ,ℝ) ∞ F)
    (x : (I8).boundary M) (i : Fin 7) :
    HasDerivAt (F ∘ curve x i) (slope F x i) 0 := by
  have hd : ContDiffWithinAt ℝ 1 (F ∘ (extChartAt I8 (x:M)).symm) (range I8)
      (extChartAt I8 (x:M) (x:M)) :=
    (contMDiffAt_iff.mp ((hf.of_le (show 1 ≤ ∞ by exact ENat.LEInfty.out)) (x:M))).2
  have h := (hd.differentiableWithinAt le_rfl).hasFDerivWithinAt.comp_hasDerivAt_of_eq
    0 (line_axis x i) (Eventually.of_forall (line_range x i)) (line_zero x i).symm
  exact h.differentiableAt.hasDerivAt

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M] [IsManifold I8 ∞ M] in
theorem bump_bound {q : M} (b : SmoothBumpFunction I8 q)
    {K : ℝ} (hk : 0 < K)
    (h : ∀ x : (I8).boundary M, (x:M) ∈ tsupport b → ∀ i,
      ‖tangentCoordChange I8 (x:M) q (x:M) (axis x i)‖ ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : (I8).boundary M,
      |b (x:M)| ≤ B ∧ ∀ i, |slope b x i| ≤ B := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.toContDiffBump.hasCompactSupport
    (b.toContDiffBump.contDiff (n:=1)) le_rfl
  refine ⟨1+L*K,by positivity,fun x => ⟨?_,?_⟩⟩
  · rw [abs_of_nonneg b.nonneg]
    exact b.le_one.trans (le_add_of_nonneg_right (by positivity))
  intro i
  by_cases hx : (x:M) ∈ tsupport b
  · have hs := b.tsupport_subset_extChartAt_source hx
    have hd := chart_rate q x i hs
    have hF := (b.toContDiffBump.contDiff (n:=1)).differentiable le_rfl
    have h₁ := (hF _).hasFDerivAt.comp_hasDerivAt 0 hd
    have h₂ : (b ∘ curve x i) =ᶠ[𝓝 0] b.toContDiffBump ∘ (extChartAt I8 q ∘ curve x i) :=
      (b.eventuallyEq_of_mem_source (b.tsupport_subset_chartAt_source hx)).comp_tendsto
        (curve_wall x i).1
    rw [slope,(h₁.congr_of_eventuallyEq h₂).deriv,← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ hL) _).trans
      (mul_le_mul_of_nonneg_left (h x hx i) L.coe_nonneg)).trans (le_add_of_nonneg_left zero_le_one)
  have he : (b ∘ curve x i) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto (curve_wall x i).1
  rw [slope,he.deriv_eq,deriv_const,abs_zero]
  positivity

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

set_option maxHeartbeats 4400000 in
theorem local_smooth (q : (I8).boundary M) :
    ∃ U ∈ 𝓝 q, Nonempty (Patch.Local (ContMDiff I8 𝓘(ℝ,ℝ) ∞) Subtype.val curve
      (fun x => profile (p:M) x) (slope (profile (p:M))) (regularImage hc c p) U) := by
  obtain ⟨H,L,hL,he⟩ := extend hc c p q
  obtain ⟨K,hK,hk⟩ := chart_bound (q:M)
  let φ := extChartAt I8 (q:M)
  let P := par q
  let R := |H (P (q:M))| + 1
  have hR : 0 < R := by unfold R; positivity
  have ht : ContinuousAt P (q:M) :=
    projectWall.continuous.continuousAt.comp (continuousAt_extChartAt _)
  have h₀ : ∀ᶠ z in 𝓝 (q:M), |H (P z)| < R :=
    (hL.continuous.continuousAt.comp ht).abs.eventually (gt_mem_nhds (lt_add_one _))
  rw [nhds_subtype _ q] at he
  obtain ⟨W,hW,hsub⟩ := Filter.mem_comap.mp he
  have h₁ : ∀ᶠ y in 𝓝 (q:M), W ∈ 𝓝 y := eventually_eventually_nhds.mpr hW
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I8) (q:M)).mem_iff.mp
    (h₁.and (h₀.and hk))
  have hb' (x : (I8).boundary M) (hx : (x:M) ∈ tsupport b) (i : Fin 7) :=
    (hb hx).2.2.2 x rfl i
  obtain ⟨B,hB,hbb⟩ := bump_bound b hK hb'
  let a := fun n => smooth volume H n ∘ P
  let V := fun (x : (I8).boundary M) i => projectWall (tangentCoordChange I8 (x:M) (q:M) (x:M) (axis x i))
  let da := fun n (x : (I8).boundary M) i => fderiv ℝ (smooth volume H n) (P x) (V x i)
  have hP (x : (I8).boundary M) (hx : (x:M) ∈ tsupport b) (i : Fin 7) :
      HasDerivAt (P ∘ curve x i) (V x i) 0 :=
    projectWall.hasFDerivAt.comp_hasDerivAt 0 (chart_rate _ x i (hb hx).2.2.1)
  have ha (n) : ContMDiff I8 𝓘(ℝ,ℝ) ∞ (fun z => b z * a n z) := by
    apply b.contMDiff_smul (g:=a n)
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    have h₃ : ContMDiffAt I8 𝓘(ℝ,Space 7) ∞ P z :=
      (contMDiffAt_iff_contDiffAt.mpr projectWall.contDiff.contDiffAt).comp z
        (contMDiffAt_extChartAt' (I:=I8) hz)
    exact (contMDiffAt_iff_contDiffAt.mpr
      (smooth_order volume hL.continuous n ⊤).contDiffAt).comp z h₃
  have hda (n) (x : (I8).boundary M) (hx : (x:M) ∈ tsupport b) i :
      HasDerivAt (a n ∘ curve x i) (da n x i) 0 := by
    have h₃ := ((smooth_order volume hL.continuous n 1).differentiable le_rfl)
    exact (h₃ (P x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hP x hx i)
      (by rw [curve_zero])
  let A := R + L + L*(‖projectWall‖*K)
  refine Patch.cut (y:=Subtype.val) curve_zero (fun x i => (curve_wall x i).1)
    b (slope b) a da b.contMDiff ha (smooth_rate b.contMDiff) hda hB
    (show 0 ≤ A by unfold A; positivity) hbb ?_ ?_ ?_ q continuous_subtype_val b.eventuallyEq_one
  · intro n x hx
    constructor
    · exact (smooth_lip_value volume hL n (P x)).trans
        ((add_le_add (hb hx).2.1.le le_rfl).trans (le_add_of_nonneg_right (by positivity)))
    intro i
    rw [← Real.norm_eq_abs]
    have hv : ‖V x i‖ ≤ ‖projectWall‖*K := (projectWall.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb' x hx i) (norm_nonneg _))
    exact (((fderiv ℝ (smooth volume H n) (P x)).le_of_opNorm_le
      (smooth_lip_deriv volume hL n (P x)) _).trans
      (mul_le_mul_of_nonneg_left hv L.coe_nonneg)).trans (le_add_of_nonneg_left (by positivity))
  · intro x hx
    have he' := (hsub (show x ∈ Subtype.val ⁻¹' W from (show (x:M) ∈ W from mem_of_mem_nhds (hb hx).1))).1
    rw [← he']
    exact smooth_tendsto volume hL.continuous _
  intro x hx hxb i
  have hc' := (hsub (show x ∈ Subtype.val ⁻¹' W from (show (x:M) ∈ W from mem_of_mem_nhds (hb hxb).1))).2 hx
  have h₁ : (profile (p:M) ∘ curve x i) =ᶠ[𝓝 0] H ∘ (P ∘ curve x i) := by
    filter_upwards [(curve_wall x i).2,(curve_wall x i).1 (hb hxb).1] with t hu hw
    exact (hsub (show (⟨curve x i t,hu⟩ : (I8).boundary M) ∈ Subtype.val ⁻¹' W from hw)).1.symm
  have h₂ := (hc'.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hP x hxb i) (by rw [Function.comp_apply,curve_zero])
  rw [slope,(h₂.congr_of_eventuallyEq h₁).deriv]
  exact ((ContinuousLinearMap.apply ℝ ℝ (V x i)).continuous.tendsto _).comp
    (smooth_local_deriv volume hc')

theorem approximation :
    ∃ u : Patch.Sequence (ContMDiff I8 𝓘(ℝ,ℝ) ∞) Subtype.val (curve (M:=M)),
      Patch.Matches u (fun x => profile (p:M) x) (slope (profile (p:M))) (regularImage hc c p) univ := by
  haveI : CompactSpace ((I8).boundary M) := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  refine Patch.finite curve_zero contMDiff_const ?_ (local_smooth hc c p)
  intro a b c ha hb hd
  exact ha.add ((contMDiff_const.sub hb).mul hd)

end Approx

end BoundaryArea.Eight
end

/-! ## SmallLap -/
/-! 只需指定法向导数并使体内的拉普拉斯平方积分任意小。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance minTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Collar
namespace Problem
variable (hc : (height8.boundaryForm M).lower 1)
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

def SmallLap (μ : Measure M) (f : M → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : Potential M,
    Prescribed hc u f (avg (surface ((I8).boundary M)) (fun x => f (x:M))) ∧
    Integrable (fun y => (lap u.val y)^2) μ ∧ (∫ y, (lap u.val y)^2 ∂μ) ≤ ε

theorem of_harmonic {f : M → ℝ} {u : Potential M}
    (hu : Prescribed hc u f (avg (surface ((I8).boundary M)) (fun x => f (x:M))))
    (hl : ∀ᵐ y ∂μ, lap u.val y = 0) : SmallLap hc μ f := by
  intro ε hε
  have he : (fun y => (lap u.val y)^2) =ᵐ[μ] (fun _ => (0:ℝ)) := by
    filter_upwards [hl] with y hy
    simp [hy]
  refine ⟨u,hu,(integrable_zero _ _ _).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_zero]
  exact hε.le

theorem of_density [IsFiniteMeasure μ] (hs : ByParts hc μ)
    [IsFiniteMeasure (surface ((I8).boundary M))] (hne : (surface ((I8).boundary M)).real univ ≠ 0)
    {f : M → ℝ} (hf : Integrable (fun x : (I8).boundary M => f (x:M)) (surface ((I8).boundary M)))
    (ha : NeumannApprox hc μ f) : SmallLap hc μ f := by
  obtain ⟨K,v,hk,h⟩ := ha
  have hv : (∫ y, v y ∂μ) = 0 := by
    obtain ⟨u,hu,hl⟩ := h 0 K.zero_mem
    rw [sub_zero] at hu
    rw [← integral_congr_ae hu,(hs u).2]
    simp_rw [prescribed_value hc hl]
    exact centered hf hne
  intro ε hε
  have hh : ∃ z ∈ K, (∫ y, (v y - z y)^2 ∂μ) < ε := by
    by_contra! hn
    exact hε.not_ge (scalar_bound K hk v hv hn)
  obtain ⟨z,hz,he⟩ := hh
  obtain ⟨u,hu,hl⟩ := h z hz
  refine ⟨u,hl,((Lp.memLp (v-z)).integrable_sq).congr ?_,?_⟩
  · filter_upwards [hu] with y hy
    simp only [hy]
  apply le_trans _ he.le
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hu,Lp.coeFn_sub v z] with y hy hz'
  rw [hy,hz',Pi.sub_apply]

def CurrentParts (μ : Measure M) : Prop :=
  ∀ u : Potential M, Stokes μ (surface ((I8).boundary M))
    (bulk u.val) (outward hc u) (alongWall hc u)

theorem lower_test (hr : RicciSign I8 M)
    (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) (hs : CurrentParts hc μ)
    {f : M → ℝ} {e : (I8).boundary M → ℝ}
    (hder : ∀ x, wallEnergy f x (e x)) (ha : SmallLap hc μ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : (I8).boundary M → ℝ, Integrable Q (surface ((I8).boundary M)) ∧
      (∀ x, Q x ≤ Score (surface ((I8).boundary M)) (fun x => f (x:M)) e x) ∧
      -ε ≤ ∫ x, Q x ∂surface ((I8).boundary M) := by
  obtain ⟨u,hu,hi,hb⟩ := ha ε hε
  have h := hs u
  refine ⟨_,h.intSide.sub h.intNormal,?_,?_⟩
  · intro x
    have he := boundary_bound hc u x (prescribed_energy hc hu x (hder x))
    rw [prescribed_value hc hu] at he
    change alongWall hc u x - outward hc u x ≤ e x - 7 * (f (x:M) - avg (surface ((I8).boundary M)) (fun x => f (x:M)))^2
    linarith only [he]
  simp only [Pi.sub_apply]
  rw [integral_sub h.intSide h.intNormal,h.closed,zero_sub,← h.total,neg_le_neg_iff]
  refine (integral_mono_ae h.intBulk hi ?_).trans hb
  filter_upwards [hin] with y hy
  exact interior_reilly hr hy coord (u.inside y hy)

end Problem

end BoundaryArea.Eight
end

/-! ## Passage -/
/-! 从近似 Neumann 问题到实际最短弦的谱校正项。 -/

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
local instance passTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann ExitCoordinates Approx Problem Collar
variable [IsManifold I8 ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)]

set_option maxHeartbeats 4200000 in
theorem spectrum_of_small_lap (hc : (height8.boundaryForm M).lower 1)
    (hr : RicciSign I8 M) {μ : Measure M}
    (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) (hs : CurrentParts hc μ)
    (ha : ∀ f : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) ∞ f → SmallLap hc μ f)
    (p : (I8).boundary M) :
    Spectral (surface ((I8).boundary M)) (fun x => half (p,x))
      (fun x => measuredCos (p,x)) := by
  haveI : CompactSpace ((I8).boundary M) := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  let ν := surface ((I8).boundary M)
  let c := referenceDir
  obtain ⟨u,hu⟩ := approximation hc c p
  let f := fun x : (I8).boundary M => profile (p:M) (x:M)
  let e := fun x => 4*half (p,x)^2 * (1-measuredCos (p,x)^2)
  let F := fun n (x : (I8).boundary M) => u.f n (x:M)
  let E := fun n => Approx.energy (u.f n)
  have hm (n) : AEStronglyMeasurable (F n) ν :=
    ((u.regular n).continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hf : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x => (hu x (mem_univ _)).1
  have hE (n x) : E n x = ∑ i, (u.d n x i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Approx.slope,(u.rate n x i).deriv]
  have he : ∀ᵐ x ∂ν, Tendsto (fun n => E n x) atTop (𝓝 (e x)) := by
    have h₀ : ∀ᵐ x ∂ν, x ∈ regularImage hc c p := (naturalCoordinates hc c).full hc c p
    filter_upwards [h₀] with x hx
    have h₁ := (hu x (mem_univ _)).2 hx
    have h₂ : Approx.energy (profile (p:M)) x = e x := by
      rw [energy_value _ _ (profile_energy hc c p hx)]
      obtain ⟨v,hv,rfl⟩ := hx
      unfold e
      rw [(proxy_agrees hc c p hv).1]
    simp_rw [hE,← h₂]
    exact tendsto_finset_sum _ fun i _ => (h₁ i).pow 2
  have ht : Measurable (fun x => half (p,x)) := by unfold half; fun_prop
  have hz : Measurable (fun x => measuredCos (p,x)) :=
    measuredCos_meas.comp (measurable_const.prodMk measurable_id)
  have hem : AEStronglyMeasurable e ν :=
    ((measurable_const.mul (ht.pow_const 2)).mul
      (measurable_const.sub (hz.pow_const 2))).aestronglyMeasurable
  obtain ⟨B,_,hb⟩ := u.bound
  have hB (n x) : ‖F n x‖ ≤ B := (hb n x).1
  have hK (n x) : ‖E n x‖ ≤ 7*B^2 := by
    rw [hE,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ _i : Fin 7, B^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hb n x).2 i) _
      _ = _ := by simp
  have h := tested_of_lower hm hf he hem hB hK (fun n _ hε =>
    lower_test hc hr hin hs (smooth_energy (u.regular n)) (ha _ (u.regular n)) hε)
  exact h.spec (Eventually.of_forall (profile_half p)) (Eventually.of_forall fun _ => rfl)

end BoundaryArea.Eight
end
