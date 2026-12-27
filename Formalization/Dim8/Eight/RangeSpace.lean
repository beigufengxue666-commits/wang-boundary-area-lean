import Eight.TraceExtension
import Eight.SmoothLimit

/-! ## Lin -/
/-! 势函数、拉普拉斯与法向迹对线性组合的相容性。 -/
noncomputable section
set_option maxHeartbeats 1350000
open Set Filter Topology
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {u v : E → ℝ} {x : E} {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem grad_linear (a b : ℝ) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    grad g (fun y => a * u y + b * v y) x = a • grad g u x + b • grad g v x := by
  have hd := ((hu.hasFDerivAt.const_mul a).fun_add (hv.hasFDerivAt.const_mul b)).fderiv
  unfold grad
  rw [hd,map_add,map_smul,map_smul]

theorem div_linear (p : Frame ι E) (a b : ℝ) (hg : MetricAt g x)
    (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x) :
    divAt p (gamma g) (grad g (fun y => a * u y + b * v y)) x =
      a * divAt p (gamma g) (grad g u) x + b * divAt p (gamma g) (grad g v) x := by
  have he : grad g (fun y => a * u y + b * v y) =ᶠ[𝓝 x] fun y =>
      a • grad g u y + b • grad g v y := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with y hy hz
    exact grad_linear a b (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have h₁ := (grad_regular hg hu).differentiableAt (by norm_num)
  have h₂ := (grad_regular hg hv).differentiableAt (by norm_num)
  have hd := ((h₁.hasFDerivAt.const_smul a).add (h₂.hasFDerivAt.const_smul b)).congr_of_eventuallyEq he
  unfold divAt field nabla
  rw [hd.fderiv,he.eq_of_nhds]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

end BoundaryArea.Neumann
end

attribute [local irreducible] Matrix.detRowAlternating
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
local instance linTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann

def combine (a b : ℝ) (u v : Potential M) : Potential M where
  val y := a * u.val y + b * v.val y
  inside y hy := (contDiffAt_const.mul (u.inside y hy)).add (contDiffAt_const.mul (v.inside y hy))
  ext x z := a * u.ext x z + b * v.ext x z
  smooth x := (contDiffAt_const.mul (u.smooth x)).add (contDiffAt_const.mul (v.smooth x))
  agrees x := by
    filter_upwards [u.agrees x,v.agrees x] with z hz hw
    rw [hz,hw]
    rfl

theorem lap_combine (a b : ℝ) (u v : Potential M) {y : M} (hy : y ∈ (I8).interior M) :
    lap (combine a b u v).val y = a * lap u.val y + b * lap v.val y :=
  div_linear coord a b (interiorMetric I8 hy) (u.inside y hy) (v.inside y hy)

variable (hc : (height8.boundaryForm M).lower 1)

theorem normal_combine (a b : ℝ) (u v : Potential M) (x : (I8).boundary M) :
    normal hc (combine a b u v) x =ᶠ[𝓝 (extChartAt I8 (x:M) (x:M))]
      fun y => a * normal hc u x y + b * normal hc v x y := by
  filter_upwards [(u.smooth x).eventually (by simp),(v.smooth x).eventually (by simp)] with z h₁ h₂
  let g := wallG hc x
  change g z _ (grad g (fun y => a * u.ext x y + b * v.ext x y) z) = _
  rw [grad_linear a b (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)),
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

end Problem

end BoundaryArea.Eight
end

/-! ## Range -/
/-! 单一齐次 Neumann 拉普拉斯像的稠密性足够用于全部光滑边界数据。 -/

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
local instance rangeTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Fermi



open Neumann Collar

variable (hc : (height8.boundaryForm M).lower 1)
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

def Homogeneous (u : Potential M) : Prop :=
  ∀ x : (I8).boundary M, normal hc u x =ᶠ[
    𝓝[{y | height8.h y = 0}] (extChartAt I8 (x:M) (x:M))] (fun _ => 0)

omit [MeasurableSpace M] [BorelSpace M] in
theorem homogeneous_combine {u v : Potential M} (hu : Homogeneous hc u)
    (hv : Homogeneous hc v) (a b : ℝ) : Homogeneous hc (combine a b u v) := by
  intro x
  filter_upwards [(normal_combine hc a b u v x).filter_mono nhdsWithin_le_nhds,
    hu x,hv x] with y h h₁ h₂
  rw [h,h₁,h₂,mul_zero,mul_zero,add_zero]

omit [MeasurableSpace M] [BorelSpace M] in
theorem preserve_data {u v : Potential M} {f : M → ℝ} {c : ℝ}
    (hu : Prescribed hc u f c) (hv : Homogeneous hc v) :
    Prescribed hc (combine 1 (-1) u v) f c := by
  intro x
  filter_upwards [(normal_combine hc 1 (-1) u v x).filter_mono nhdsWithin_le_nhds,
    hu x,hv x] with y h h₁ h₂
  rw [h,h₁,h₂,mul_zero,one_mul,add_zero]

def image (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) : Submodule ℝ (Sq μ) where
  carrier := {z | ∃ u : Potential M, Homogeneous hc u ∧ ∀ᵐ y ∂μ, lap u.val y = z y}
  zero_mem' := by
    obtain ⟨u,hu⟩ := extend_potential (M:=M) (u:=fun _ => 0) contMDiff_const
    refine ⟨combine 0 0 u u,?_,?_⟩
    · intro x
      filter_upwards [(normal_combine hc 0 0 u u x).filter_mono nhdsWithin_le_nhds] with y hy
      rw [hy,zero_mul,add_zero]
    filter_upwards [hin,Lp.coeFn_zero ℝ 2 μ] with y hy hz
    rw [lap_combine _ _ _ _ hy,zero_mul,add_zero,hz]
    rfl
  add_mem' := by
    rintro z w ⟨u,hu,hl⟩ ⟨v,hv,hk⟩
    refine ⟨_,homogeneous_combine hc hu hv 1 1,?_⟩
    filter_upwards [hin,hl,hk,Lp.coeFn_add z w] with y hy h₁ h₂ h₃
    rw [lap_combine _ _ _ _ hy,h₁,h₂,one_mul,one_mul,h₃,Pi.add_apply]
  smul_mem' := by
    rintro a z ⟨u,hu,hl⟩
    refine ⟨_,homogeneous_combine hc hu hu a 0,?_⟩
    filter_upwards [hin,hl,Lp.coeFn_smul a z] with y hy h₁ h₂
    rw [lap_combine _ _ _ _ hy,h₁,zero_mul,add_zero,h₂,Pi.smul_apply,smul_eq_mul]

variable [IsManifold I8 ∞ M] [CompactSpace M]

theorem approximate_of_image (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M)
    (hl : ∀ u : Potential M, ContMDiff I8 𝓘(ℝ,ℝ) 3 u.val → MemLp (lap u.val) 2 μ)
    (h : OnlyConstants (image hc hin))
    {f : M → ℝ} (hf : ContMDiff I8 𝓘(ℝ,ℝ) ∞ f) : NeumannApprox hc μ f := by
  obtain ⟨u,hu,hs,_⟩ := lift hc f hf (avg (surface ((I8).boundary M)) (fun x => f (x:M)))
  let v := (hl u hs).toLp (lap u.val)
  refine ⟨image hc hin,v,h,?_⟩
  rintro z ⟨w,hw,hz⟩
  refine ⟨_,?_,preserve_data hc hu hw⟩
  have hv : v =ᵐ[μ] lap u.val := (hl u hs).coeFn_toLp
  filter_upwards [hin,hz,hv,Lp.coeFn_sub v z] with y hy h₁ h₂ h₃
  rw [lap_combine _ _ _ _ hy,h₁,h₃,Pi.sub_apply,h₂,one_mul,neg_one_mul,sub_eq_add_neg]

end Problem

end BoundaryArea.Eight
end
