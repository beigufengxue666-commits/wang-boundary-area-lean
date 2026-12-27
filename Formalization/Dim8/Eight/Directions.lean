import Eight.Poincare
import Eight.GeometricReilly
import Eight.Glue
import Eight.LocalProfile

/-! 在每个边界点用该点的图定义七条曲线。无需让这组方向随基点连续变化。 -/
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
local instance curveTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open ExitCoordinates
namespace Approx

def basis (x : (I8).boundary M) (i : Fin 7) : TangentSpace I8 (x:M) :=
  (height8.basis x i).val

def axis (x : (I8).boundary M) (i : Fin 7) : Space 8 := coframe I8 (x:M) (basis x i)

def line (x : (I8).boundary M) (i : Fin 7) (t : ℝ) :=
  extChartAt I8 (x:M) (x:M) + t • axis x i

def curve (x : (I8).boundary M) (i : Fin 7) :=
  (extChartAt I8 (x:M)).symm ∘ line x i

def slope (f : M → ℝ) (x : (I8).boundary M) (i : Fin 7) := deriv (f ∘ curve x i) 0

def energy (f : M → ℝ) (x : (I8).boundary M) := ∑ i, (slope f x i)^2

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem basis_unit (x : (I8).boundary M) (i : Fin 7) : ‖basis x i‖ = 1 :=
  (height8.basis x).orthonormal.1 i

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem axis_tan (x : (I8).boundary M) (i : Fin 7) : height8.h (axis x i) = 0 :=
  (height8.tangent_iff x (basis x i)).mp (height8.basis x i).property

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem line_zero (x : (I8).boundary M) (i : Fin 7) :
    line x i 0 = extChartAt I8 (x:M) (x:M) := by simp [line]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem curve_zero (x : (I8).boundary M) (i : Fin 7) : curve x i 0 = (x:M) := by
  rw [curve,Function.comp_apply,line_zero,(extChartAt I8 (x:M)).left_inv (mem_extChartAt_source _)]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem line_axis (x : (I8).boundary M) (i : Fin 7) : HasDerivAt (line x i) (axis x i) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis x i)).const_add
    (extChartAt I8 (x:M) (x:M))

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem line_wall (x : (I8).boundary M) (i : Fin 7) (t : ℝ) :
    height8.h (line x i t) = 0 := by
  rw [line,map_add,map_smul,axis_tan,smul_zero,add_zero,height8.zero_height]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem line_range (x : (I8).boundary M) (i : Fin 7) (t : ℝ) :
    line x i t ∈ range I8 := by
  rw [height8.model]
  exact (line_wall x i t).ge

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem curve_wall (x : (I8).boundary M) (i : Fin 7) :
    Tendsto (curve x i) (𝓝 0) (𝓝 ((x:M))) ∧
    ∀ᶠ t in 𝓝 0, curve x i t ∈ (I8).boundary M := by
  let φ := extChartAt I8 (x:M)
  have ht : Tendsto (line x i) (𝓝 0) (𝓝[range I8] (φ (x:M))) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(line_zero x i) ▸ (line_axis x i).continuousAt.tendsto,
      Eventually.of_forall (line_range x i)⟩
  have hs : Tendsto φ.symm (𝓝[range I8] (φ (x:M))) (𝓝 (x:M)) :=
    (map_extChartAt_symm_nhdsWithin_range (I:=I8) (x:M)).le
  refine ⟨Tendsto.comp hs ht,?_⟩
  filter_upwards [ht (extChartAt_target_mem_nhdsWithin (I:=I8) (x:M))] with t ht'
  apply (wall_chart (φ.map_target ht')).mpr
  change φ (φ.symm (line x i t)) 0 = 0
  rw [φ.right_inv ht']
  exact line_wall x i t

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem energy_value (f : M → ℝ) (x : (I8).boundary M) {e : ℝ} (h : wallEnergy f x e) :
    energy f x = e := by
  obtain ⟨A,V,hA,hV,hG,he⟩ := h
  let g := metricIn I8 (x:M) (extChartAt I8 (x:M) (x:M))
  have hd (i) : slope f x i = g V (axis x i) := by
    have hd := hA.comp_hasDerivAt_of_eq 0 (line_axis x i)
      (Eventually.of_forall (line_wall x i)) (line_zero x i).symm
    exact hd.deriv.trans (hG _ (axis_tan x i))
  have hn : g (coframe I8 (x:M) (height8.normal (x:M))) V = 0 := by
    obtain ⟨v,rfl⟩ := (coframe I8 (x:M)).surjective V
    rw [show g = _ from rfl,metric_center,height8.normal_inner,show height8.h _ = 0 from hV,
      mul_zero,neg_zero]
  have hu : ∑ i, g (axis x i) V • axis x i = V := by
    have h₀ := chart_expansion (x:M) (terminalBasis x) (terminal_orth x) V
    rw [Fin.sum_univ_succ] at h₀
    change g (coframe I8 (x:M) (height8.normal (x:M))) V • _ +
      ∑ i, g (axis x i) V • axis x i = V at h₀
    rwa [hn,zero_smul,zero_add] at h₀
  have hp : Positive g := (positive_in I8 (x:M)).self_of_nhdsWithin (mem_range_self _)
  have hk := congrArg (g V) hu
  rw [map_sum] at hk
  rw [energy,← he,← hk]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd,map_smul,smul_eq_mul,hp.symm (axis x i) V,pow_two]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem chart_rate (q : M) (x : (I8).boundary M) (i : Fin 7)
    (h : (x:M) ∈ (extChartAt I8 q).source) :
    HasDerivAt (extChartAt I8 q ∘ curve x i)
      (tangentCoordChange I8 (x:M) q (x:M) (axis x i)) 0 := by
  have h₀ := (change_smooth (mem_extChartAt_source _) h).differentiableWithinAt (by norm_num)
  exact h₀.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 (line_axis x i)
    (Eventually.of_forall (line_range x i)) (line_zero x i).symm

theorem chart_bound (q : M) :
    ∃ K > 0, ∀ᶠ z in 𝓝 q, z ∈ (extChartAt I8 q).source ∧
      ∀ x : (I8).boundary M, (x:M) = z → ∀ i,
        ‖tangentCoordChange I8 (x:M) q (x:M) (axis x i)‖ ≤ K := by
  haveI : IsManifold I8 1 M := IsManifold.of_le (n:=3) (by norm_num)
  haveI : IsContinuousRiemannianBundle (Space 8) (fun x : M => TangentSpace I8 x) := by
    obtain ⟨g,hg,hi⟩ := (curveTwo (M:=M)).exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  obtain ⟨K,hK,h⟩ := eventually_norm_trivializationAt_lt (Space 8)
    (fun y : M => TangentSpace I8 y) q
  refine ⟨K,hK,?_⟩
  filter_upwards [h,extChartAt_source_mem_nhds (I:=I8) q] with z hz hs
  refine ⟨hs,?_⟩
  intro x hx i
  subst z
  have h₁ := ((trivAt I8 q).continuousLinearMapAt ℝ (x:M)).le_of_opNorm_le hz.le (basis x i)
  rw [basis_unit,mul_one] at h₁
  have h₂ : (x:M) ∈ (chartAt (EuclideanHalfSpace 8) q).source := by
    rw [← extChartAt_source (I:=I8)]; exact hs
  rw [axis,center_vector]
  unfold trivAt at h₁
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core h₂] at h₁
  exact h₁

end Approx

end BoundaryArea.Eight
end
