import Eight.TraceExtension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! ## CoverJet -/
/-! 势函数的坐标延拓及其一阶换图公式。 -/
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
local instance patchTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

structure Covers (u : Potential M) (p x : M) (g : E → Form E) (f : E → ℝ) : Prop where
  source : x ∈ (φ p).source
  metric : EqOn g (metricIn I8 p) S
  atPoint : MetricAt g (φ p x)
  smooth : ContDiffAt ℝ 3 f (φ p x)
  value : f =ᶠ[𝓝[S] (φ p x)] rep u.val p

theorem covers_inside (u : Potential M) (hx : x ∈ (I8).interior M) :
    Covers u x x (metricIn I8 x) (rep u.val x) :=
  ⟨mem_extChartAt_source _,fun _ _ => rfl,interiorMetric I8 hx,u.inside x hx,EventuallyEq.rfl⟩

theorem covers_exists (hc : (height8.boundaryForm M).lower 1) (u : Potential M) (x : M) :
    ∃ g f, Covers u x x g f := by
  by_cases hx : x ∈ (I8).interior M
  · exact ⟨_,_,covers_inside u hx⟩
  let b : (I8).boundary M := ⟨x,by rw [← ModelWithCorners.compl_interior]; exact hx⟩
  exact ⟨_,_,mem_extChartAt_source _,wallG_agrees hc b,wallG_metric hc b,u.smooth b,u.agrees b⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.near (h : Covers u p x g f) : ∀ᶠ y in 𝓝 x, Covers u p y g f := by
  have ht : Tendsto (φ p) (𝓝 x) (𝓝[S] (φ p x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt' h.source,
      Eventually.of_forall fun _ => mem_range_self _⟩
  have he : ∀ᶠ z in 𝓝[S] (φ p x), f =ᶠ[𝓝[S] z] rep u.val p :=
    eventually_eventually_nhdsWithin.mpr h.value
  have hh := continuousAt_extChartAt' h.source
  filter_upwards [extChartAt_source_mem_nhds' h.source,ht.eventually he,
    hh.eventually h.atPoint.eventually,hh.eventually (h.smooth.eventually (by simp))]
    with y hy hv hp hd
  exact ⟨hy,h.metric,hp,hd,hv⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.pair (h : Covers u p x g f) (k : Covers u q x G F) (v w : E) :
    g (φ p x) v w = G (φ q x) (tangentCoordChange I8 p q x v) (tangentCoordChange I8 p q x w) := by
  rw [h.metric (show φ p x ∈ S from mem_range_self _),
    k.metric (show φ q x ∈ S from mem_range_self _)]
  exact metric_change h.source k.source v w

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.scalar (h : Covers u p x g f) (k : Covers u q x G F) (v : E) :
    fderiv ℝ f (φ p x) v = fderiv ℝ F (φ q x) (tangentCoordChange I8 p q x v) := by
  let T := φ q ∘ (φ p).symm
  have ht : T (φ p x) = φ q x := by
    unfold T
    rw [Function.comp_apply,(φ p).left_inv h.source]
  have hd : HasFDerivWithinAt T (tangentCoordChange I8 p q x) S (φ p x) :=
    hasFDerivWithinAt_tangentCoordChange ⟨h.source,k.source⟩
  have hs : MapsTo T S S := fun _ _ => mem_range_self _
  have h₁ : Tendsto T (𝓝[S] (φ p x)) (𝓝[S] (φ q x)) := by
    rw [← ht]
    exact hd.continuousWithinAt.tendsto_nhdsWithin hs
  have h₂ : Tendsto (φ p).symm (𝓝[S] (φ p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' h.source).le
  have he : f =ᶠ[𝓝[S] (φ p x)] F ∘ T := by
    filter_upwards [h.value,h₁.eventually k.value,h₂ (extChartAt_source_mem_nhds' k.source)]
      with y h₃ h₄ h₅
    rw [h₃,Function.comp_apply,h₄]
    change u.val ((φ p).symm y) = u.val ((φ q).symm (φ q ((φ p).symm y)))
    rw [(φ q).left_inv h₅]
  have hf := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s:=S)
  have hF := (k.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s:=S)
  rw [← ht] at hF
  have h₃ := hF.comp (φ p x) hd hs
  have hx : φ p x ∈ S := mem_range_self _
  have h₄ := ((I8).uniqueDiffOn _ hx).eq hf
    (h₃.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx))
  rw [ht] at h₄
  rw [h₄]
  rfl

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.inverse (h : Covers u p x g f) (k : Covers u q x G F) (v : E) :
    tangentCoordChange I8 q p x (tangentCoordChange I8 p q x v) = v :=
  (tangentCoordChange_comp (I:=I8) (w:=p) (x:=q) (y:=p) (z:=x) (v:=v)
    ⟨⟨h.source,k.source⟩,h.source⟩).trans (tangentCoordChange_self (I:=I8) (v:=v) h.source)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.grad_move (h : Covers u p x g f) (k : Covers u q x G F) :
    grad G F (φ q x) = tangentCoordChange I8 p q x (grad g f (φ p x)) := by
  obtain ⟨e,he⟩ := k.atPoint.pos.equiv
  apply e.injective
  change (e : E →L[ℝ] E →L[ℝ] ℝ) _ = (e : E →L[ℝ] E →L[ℝ] ℝ) _
  rw [← he]
  ext w
  obtain ⟨v,rfl⟩ : ∃ v, tangentCoordChange I8 p q x v = w :=
    ⟨_,k.inverse h w⟩
  rw [← h.pair k,grad_eq h.atPoint.pos,grad_eq k.atPoint.pos,h.scalar k]

end Problem

end BoundaryArea.Eight
end

/-! ## CoverField -/
/-! 共变导数、散度和 Reilly 通量在重叠图中的相容性。 -/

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
local instance frameCoverTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {X Y : E → E}

theorem Covers.field_move (h : Covers u p x g f) (k : Covers u q x G F)
    (hx : DifferentiableAt ℝ X (φ p x)) (hy : DifferentiableAt ℝ Y (φ q x))
    (hm : ∀ᶠ y in 𝓝 x, Y (φ q y) = tangentCoordChange I8 p q y (X (φ p y))) (v : E) :
    field (gamma G) Y (φ q x) (tangentCoordChange I8 p q x v) =
      tangentCoordChange I8 p q x (field (gamma g) X (φ p x) v) := by
  let z := φ p x
  let T := φ q ∘ (φ p).symm
  let L := tangentCoordChange I8 p q x
  have h₀ : T z = φ q x := by
    unfold T z
    rw [Function.comp_apply,(φ p).left_inv h.source]
  have hz : z ∈ S := mem_range_self _
  have ht : Tendsto (φ p).symm (𝓝[S] z) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' h.source).le
  have h₁ : (Y ∘ T) =ᶠ[𝓝[S] z] fun y => fderivWithin ℝ T S y (X y) := by
    filter_upwards [ht.eventually hm,extChartAt_target_mem_nhdsWithin' h.source] with a ha hb
    have he := (φ p).right_inv hb
    rw [tangentCoordChange_def,he] at ha
    exact ha
  have hd : HasFDerivWithinAt T L S z :=
    hasFDerivWithinAt_tangentCoordChange ⟨h.source,k.source⟩
  have hy' := hy.hasFDerivAt.hasFDerivWithinAt (s:=S)
  rw [← h₀] at hy'
  have ha := hy'.comp z hd (show MapsTo T S S from fun _ _ => mem_range_self _)
  have hb := (change_smooth h.source k.source).fderivWithin_right (m:=2)
    (I8).uniqueDiffOn (by norm_num) hz
  have hd' := ((hb.differentiableWithinAt (by norm_num)).hasFDerivWithinAt).clm_apply
    (hx.hasFDerivAt.hasFDerivWithinAt (s:=S))
  have he := (ha.fderivWithin ((I8).uniqueDiffOn _ hz)).symm.trans
    ((h₁.fderivWithin_eq_of_mem (𝕜:=ℝ) hz).trans (hd'.fderivWithin ((I8).uniqueDiffOn _ hz)))
  rw [h₀] at he
  have hD : fderiv ℝ Y (φ q x) (L v) = L (fderiv ℝ X z v) +
      fderivWithin ℝ (fderivWithin ℝ T S) S z v (X z) :=
    congrArg (fun A : E →L[ℝ] E => A v) he
  have hc := connection_change_on h.source k.source v (X z)
  dsimp only at hc
  rw [gamma_extension h.metric (I8).uniqueDiffOn hz h.atPoint,
    gamma_extension k.metric (I8).uniqueDiffOn (show φ q x ∈ S from mem_range_self _) k.atPoint] at hc
  change fderiv ℝ Y (φ q x) (L v) + gamma G (φ q x) (L v) (Y (φ q x)) =
    L (fderiv ℝ X z v + gamma g z v (X z))
  rw [hD,hm.self_of_nhds,add_assoc,map_add]
  exact congrArg (fun w => L (fderiv ℝ X z v) + w) hc

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.trace_move (h : Covers u p x g f) (k : Covers u q x G F)
    {A B : E →L[ℝ] E}
    (h₁ : ∀ v, B (tangentCoordChange I8 p q x v) = tangentCoordChange I8 p q x (A v)) :
    coord.tr B = coord.tr A := by
  let L := tangentCoordChange I8 p q x
  let R := tangentCoordChange I8 q p x
  have he : B = L.comp (A.comp R) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (congrArg B (k.inverse h v).symm).trans (h₁ (R v))
  have ha : (A.comp R).comp L = A := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg A (h.inverse k v)
  rw [he,Neumann.Frame.cyclic coord coord,ha]

theorem Covers.gradient_field (h : Covers u p x g f) (k : Covers u q x G F) (v : E) :
    field (gamma G) (grad G F) (φ q x) (tangentCoordChange I8 p q x v) =
      tangentCoordChange I8 p q x (field (gamma g) (grad g f) (φ p x) v) := by
  apply h.field_move k ((grad_regular h.atPoint h.smooth).differentiableAt (by norm_num))
    ((grad_regular k.atPoint k.smooth).differentiableAt (by norm_num)) _ v
  filter_upwards [h.near,k.near] with y hy ky
  exact hy.grad_move ky

theorem Covers.div_move (h : Covers u p x g f) (k : Covers u q x G F) :
    divAt coord (gamma G) (grad G F) (φ q x) = divAt coord (gamma g) (grad g f) (φ p x) :=
  h.trace_move k (h.gradient_field k)

theorem Covers.current_move (h : Covers u p x g f) (k : Covers u q x G F) :
    current coord (gamma G) (grad G F) (φ q x) =
      tangentCoordChange I8 p q x (current coord (gamma g) (grad g f) (φ p x)) := by
  unfold current flux
  have ht := h.div_move k
  unfold divAt at ht
  rw [ht,h.grad_move k,h.gradient_field k,map_sub,map_smul]

end Problem

end BoundaryArea.Eight
end

/-! ## CoverContinuous -/
/-! 势函数的拉普拉斯和 Reilly 散度在闭流形区域上的连续代表。 -/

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
local instance continuousCoverTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

theorem flip_regular {z : E} (hg : MetricAt g z) :
    ContDiffAt ℝ 1 (fun y => (gamma g y).flip) z := by
  apply hg.regular.congr_of_eventuallyEq
  filter_upwards [hg.eventually] with y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact hy.symm w v

theorem current_regular {z : E} (hg : MetricAt g z) (hf : ContDiffAt ℝ 3 f z) :
    ContDiffAt ℝ 1 (current coord (gamma g) (grad g f)) z := by
  let X := grad g f
  have hX : ContDiffAt ℝ 2 X z := grad_regular hg hf
  have h₁ : ContDiffAt ℝ 1 X z := hX.of_le (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (field (gamma g) X) z :=
    (hX.fderiv_right (m:=1) (by norm_num)).add ((flip_regular hg).clm_apply h₁)
  exact ((coord.tr.contDiff.contDiffAt.comp z h₂).smul h₁).sub (h₂.clm_apply h₁)

theorem div_continuous {z : E} (hg : MetricAt g z) {X : E → E} (hX : ContDiffAt ℝ 1 X z) :
    ContinuousAt (divAt coord (gamma g) X) z := by
  have h₁ : ContinuousAt (fderiv ℝ X) z :=
    (hX.fderiv_right (m:=0) (by simp)).continuousAt
  have h₂ : ContinuousAt (field (gamma g) X) z :=
    h₁.add ((flip_regular hg).continuousAt.clm_apply hX.continuousAt)
  exact coord.tr.continuous.continuousAt.comp h₂

theorem Covers.bulk_move (h : Covers u p x g f) (k : Covers u q x G F) :
    divAt coord (gamma G) (current coord (gamma G) (grad G F)) (φ q x) =
      divAt coord (gamma g) (current coord (gamma g) (grad g f)) (φ p x) := by
  apply h.trace_move k
  apply h.field_move k ((current_regular h.atPoint h.smooth).differentiableAt le_rfl)
    ((current_regular k.atPoint k.smooth).differentiableAt le_rfl)
  filter_upwards [h.near,k.near] with y hy ky
  exact hy.current_move ky

theorem scalar_extension (hc : (height8.boundaryForm M).lower 1) (u : Potential M)
    (A : (E → Form E) → (E → ℝ) → E → ℝ)
    (ha : ∀ {g f z}, MetricAt g z → ContDiffAt ℝ 3 f z → ContinuousAt (A g f) z)
    (he : ∀ {p q x g G f F}, Covers u p x g f → Covers u q x G F →
      A G F (φ q x) = A g f (φ p x)) :
    ∃ L : M → ℝ, Continuous L ∧ ∀ x ∈ (I8).interior M,
      L x = A (metricIn I8 x) (rep u.val x) (φ x x) := by
  choose g f h using covers_exists hc u
  let L := fun y => A (g y) (f y) (φ y y)
  refine ⟨L,continuous_iff_continuousAt.mpr ?_,fun y hy => he (covers_inside u hy) (h y)⟩
  intro y
  have h₁ := (ha (h y).atPoint (h y).smooth).comp (continuousAt_extChartAt (I:=I8) y)
  apply h₁.congr_of_eventuallyEq
  filter_upwards [(h y).near] with z hz
  exact he hz (h z)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hc : (height8.boundaryForm M).lower 1)

include hc in
theorem lap_mem (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) (u : Potential M) : MemLp (lap u.val) 2 μ := by
  obtain ⟨L,hL,hl⟩ := scalar_extension hc u (fun g f => divAt coord (gamma g) (grad g f))
    (fun hg hf => div_continuous hg ((grad_regular hg hf).of_le (by norm_num))) Covers.div_move
  have h : MemLp L 2 μ := hL.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h.ae_eq (hin.mono fun y hy => hl y hy)

include hc in
theorem bulk_integrable (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M) (u : Potential M) :
    Integrable (bulk u.val) μ := by
  obtain ⟨L,hL,hl⟩ := scalar_extension hc u
    (fun g f => divAt coord (gamma g) (current coord (gamma g) (grad g f)))
    (fun hg hf => div_continuous hg (current_regular hg hf)) Covers.bulk_move
  have h : Integrable L μ := hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h.congr (hin.mono fun y hy => hl y hy)

end Problem

end BoundaryArea.Eight
end

/-! ## FluxContinuous -/
/-! 外法向通量的全局连续性。 -/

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
local instance wallCoverTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

open Fermi
variable {b : (I8).boundary M}

theorem covers_wall (hc : (height8.boundaryForm M).lower 1)
    (u : Potential M) (b : (I8).boundary M) :
    Covers u (b:M) (b:M) (wallG hc b) (u.ext b) :=
  ⟨mem_extChartAt_source _,wallG_agrees hc b,wallG_metric hc b,u.smooth b,u.agrees b⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.outer_move (h : Covers u p (b:M) g f) (k : Covers u q (b:M) G F) :
    outer G height8.h (φ q (b:M)) =
      tangentCoordChange I8 p q (b:M) (outer g height8.h (φ p (b:M))) := by
  have h₁ := h.metric (show φ p (b:M) ∈ S from mem_range_self _)
  have h₂ := k.metric (show φ q (b:M) ∈ S from mem_range_self _)
  have h₃ := inward_chart (x:=b) h.source k.source (h₁ ▸ h.atPoint.pos) (h₂ ▸ k.atPoint.pos)
  have hv : inward g height8.h (φ p (b:M)) = inward (metricIn I8 p) height8.h (φ p (b:M)) := by
    unfold inward spanNorm up
    rw [h₁]
  have hw : inward G height8.h (φ q (b:M)) = inward (metricIn I8 q) height8.h (φ q (b:M)) := by
    unfold inward spanNorm up
    rw [h₂]
  rw [outer,outer,hv,hw,map_neg,h₃]

variable (hc : (height8.boundaryForm M).lower 1)

theorem pairing_continuous {z : E} (hg : MetricAt g z) {X : E → E} (hX : ContinuousAt X z) :
    ContinuousAt (fun y => g y (outer g height8.h y) (X y)) z :=
  (hg.smooth.continuousAt.clm_apply
    (inward_smooth hg height8.nonzero).continuousAt.neg).clm_apply hX

theorem normal_continuous (u : Potential M) : Continuous (normalAt hc u) := by
  rw [continuous_iff_continuousAt]
  intro b
  have h := covers_wall hc u b
  have ht : ContinuousAt (fun a : (I8).boundary M => φ (b:M) (a:M)) b :=
    (continuousAt_extChartAt (I:=I8) (b:M)).comp continuous_subtype_val.continuousAt
  have h₁ := pairing_continuous h.atPoint (grad_regular h.atPoint h.smooth).continuousAt
  apply (h₁.comp (f:=fun a : (I8).boundary M => φ (b:M) (a:M)) ht).congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.eventually h.near] with a ha
  have hk := covers_wall hc u a
  change wallG hc a (φ (a:M) (a:M)) _ _ = wallG hc b (φ (b:M) (a:M)) _ _
  rw [ha.outer_move hk,ha.grad_move hk,← ha.pair hk]

theorem outward_continuous (u : Potential M) : Continuous (outward hc u) := by
  rw [continuous_iff_continuousAt]
  intro b
  have h := covers_wall hc u b
  have ht : ContinuousAt (fun a : (I8).boundary M => φ (b:M) (a:M)) b :=
    (continuousAt_extChartAt (I:=I8) (b:M)).comp continuous_subtype_val.continuousAt
  have h₁ := pairing_continuous h.atPoint (current_regular h.atPoint h.smooth).continuousAt
  apply (h₁.comp (f:=fun a : (I8).boundary M => φ (b:M) (a:M)) ht).congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.eventually h.near] with a ha
  have hk := covers_wall hc u a
  change wallG hc a (φ (a:M) (a:M)) _ _ = wallG hc b (φ (b:M) (a:M)) _ _
  rw [ha.outer_move hk,ha.current_move hk,← ha.pair hk]

end Problem

end BoundaryArea.Eight
end
