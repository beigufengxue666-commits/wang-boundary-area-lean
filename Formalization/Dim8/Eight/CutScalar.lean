import Eight.ChartFlux
import Eight.LocalFormula

/-! 由同一坐标片计算加权散度。闭支撑之外用邻域恒零，避免在边缘误删导数。 -/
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
local instance cutScalarTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {a : M → ℝ} {X : E → E}


def prepared (p : M) (g : E → Form E) (X : E → E) (a : M → ℝ) : M → ℝ :=
  (φ p).source.indicator (fun x => a x * divAt coord (gamma g) X (φ p x) +
    fderivWithin ℝ (rep a p) S (φ p x) (X (φ p x)))

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem d_zero (hx : x ∉ tsupport a) (ht : x ∈ (φ p).source) :
    fderivWithin ℝ (rep a p) S (φ p x) = 0 := by
  have h : rep a p =ᶠ[𝓝[S] (φ p x)] (fun _ => 0) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
      (map_extChartAt_symm_nhdsWithin_range' ht).le
  rw [h.fderivWithin_eq_of_mem (mem_range_self _)]
  exact (hasFDerivWithinAt_const (0:ℝ) _ S).fderivWithin ((I8).uniqueDiffOn _ (mem_range_self _))

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem prepared_zero (hx : x ∉ tsupport a) : prepared p g X a x = 0 := by
  by_cases ht : x ∈ (φ p).source
  · rw [prepared,indicator_of_mem ht,d_zero hx ht,image_eq_zero_of_notMem_tsupport hx]
    simp
  exact indicator_of_notMem ht _

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem prepared_continuous (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    (hX : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 X (φ p x)) :
    Continuous (prepared p g X a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · have h := hs x hx
    have hp := continuousAt_extChartAt' h.source
    have ht : Tendsto (φ p) (𝓝 x) (𝓝[S] (φ p x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall fun _ => mem_range_self _⟩
    have hf := (rep_regular ha h.source).fderivWithin_right (m:=0)
      (I8).uniqueDiffOn (by norm_num) (mem_range_self _)
    have hd : ContinuousAt (fun y => fderivWithin ℝ (rep a p) S (φ p y)) x :=
      hf.continuousWithinAt.tendsto.comp ht
    have hv := (ha.continuous.continuousAt.mul
      ((div_continuous h.atPoint (hX x hx)).comp hp)).add
        (hd.clm_apply ((hX x hx).continuousAt.comp hp))
    apply hv.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds' h.source] with y hy
    exact indicator_of_mem hy _
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx] with y hy
    exact prepared_zero hy

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem scalar_move (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hp : x ∈ (φ p).source) (hq : x ∈ (φ q).source) (v : E) :
    fderivWithin ℝ (rep a p) S (φ p x) v =
      fderivWithin ℝ (rep a q) S (φ q x) (tangentCoordChange I8 p q x v) := by
  let T := φ q ∘ (φ p).symm
  have ht : T (φ p x) = φ q x := by simp only [T,Function.comp_apply,(φ p).left_inv hp]
  have hd : HasFDerivWithinAt T (tangentCoordChange I8 p q x) S (φ p x) :=
    hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩
  have h₂ : Tendsto (φ p).symm (𝓝[S] (φ p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  have he : rep a p =ᶠ[𝓝[S] (φ p x)] rep a q ∘ T := by
    filter_upwards [h₂ (extChartAt_source_mem_nhds' hq)] with z hz
    simp only [Function.comp_apply,rep,T,(φ q).left_inv hz]
  have hF := ((rep_regular ha hq).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  rw [← ht] at hF
  have h₃ := hF.comp (φ p x) hd (show MapsTo T S S from fun _ _ => mem_range_self _)
  have h₄ : φ p x ∈ S := mem_range_self _
  rw [he.fderivWithin_eq_of_mem h₄,h₃.fderivWithin ((I8).uniqueDiffOn _ h₄),ht]
  rfl

end Body


end BoundaryArea.Eight
end