import Eight.Volume

/-! ## Minor -/
/-! 边界的 Gram 矩阵是体度量 Gram 矩阵的主子矩阵。 -/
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
local instance minorTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem Fermi ExitCoordinates
local notation "φ" => extChartAt I8
local notation "E" => Space 8

theorem e_axis (i : Fin 8) : coord.e i = axis i := by
  ext j
  simp [coord,axis,PiLp.basisFun_apply,EuclideanSpace.basisFun_apply,Pi.single_apply]

theorem e_height (i : Fin 8) : height8.h (coord.e i) = if i = 0 then 1 else 0 := by
  change coord.e i 0 = _
  simp [e_axis,axis,PiLp.basisFun_apply,Pi.single_apply,eq_comm]

theorem a_height : coord.a 0 = height8.h := by
  ext v
  change inner ℝ (coord.e 0) v = v 0
  rw [e_axis,real_inner_comm]
  simp [axis,PiLp.inner_apply,PiLp.basisFun_apply]

theorem e_wall (i : Fin 7) : wall (ExitProjection.axis i) = coord.e i.succ := by
  rw [e_axis]
  ext j
  cases j using Fin.cases
  · simp [wall_zero,axis,PiLp.basisFun_apply]
  rename_i k
  change ExitProjection.axis i k = axis i.succ k.succ
  simp [ExitProjection.axis,axis,PiLp.basisFun_apply,Pi.single_apply]

def minor (g : E → Form E) (z : E) := (gram coord (g z)).submatrix Fin.succ Fin.succ

theorem minor_formula {g : E → Form E} {z : E} (hp : Positive (g z)) :
    (minor g z).det = height8.h (up g height8.h z) * (gram coord (g z)).det :=
  minor_gram (m:=7) coord e_height a_height _ (up_eq hp)

theorem flux_density {g : E → Form E} {z : E} (hp : Positive (g z)) (v : E) :
    Real.sqrt (minor g z).det * g z (outer g height8.h z) v =
      -(volumeDensity coord g z * height8.h v) := by
  rw [outer,inward,← neg_smul]
  exact normal_density (m:=7) coord e_height a_height _ (up_eq hp) (up_pos hp height8.nonzero) v

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem gram_positive {p x : M} (hp : x ∈ (φ p).source) :
    0 < (gram coord (metricIn I8 p (φ p x))).det := by
  obtain ⟨L,hL⟩ := normalized x
  let T := tangentCoordChange I8 p x x
  let D := L.symm.toContinuousLinearMap.comp T
  have ht (v : E) : tangentCoordChange I8 x p x (T v) = v :=
    (tangentCoordChange_comp (I:=I8) (w:=p) (x:=x) (y:=p) (z:=x) (v:=v)
      ⟨⟨hp,mem_extChartAt_source _⟩,hp⟩).trans (tangentCoordChange_self (I:=I8) (v:=v) hp)
  have hi : Function.Injective D := L.symm.injective.comp (Function.LeftInverse.injective ht)
  have hd : D.det ≠ 0 := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).isUnit_det'.ne_zero
  have he (i j : Fin 8) : gram coord (metricIn I8 p (φ p x)) i j =
      inner ℝ (D (axis i)) (D (axis j)) := by
    change metricIn I8 p (φ p x) (coord.e i) (coord.e j) =
      inner ℝ (L.symm (T (axis i))) (L.symm (T (axis j)))
    rw [← hL,L.apply_symm_apply,L.apply_symm_apply,e_axis,e_axis]
    exact metric_change hp (mem_extChartAt_source _) _ _
  apply Real.sqrt_pos.mp
  exact (abs_pos.mpr hd).trans_eq (jacobian D he).symm

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem wall_metric {p : M} {x : (I8).boundary M} (hp : (x:M) ∈ (φ p).source) :
    Density.wallGram x ((tangentCoordChange I8 p (x:M) (x:M)).comp wall) =
      minor (metricIn I8 p) (φ p (x:M)) := by
  apply Matrix.ext
  intro i j
  let T := tangentCoordChange I8 p (x:M) (x:M)
  let A := (coframe I8 (x:M)).symm
  change inner ℝ (A (T (wall (ExitProjection.axis i)))) (A (T (wall (ExitProjection.axis j)))) =
    metricIn I8 p (φ p (x:M)) (coord.e i.succ) (coord.e j.succ)
  rw [e_wall,e_wall,← metric_center I8 (x:M),metric_change hp (mem_extChartAt_source _)]
  unfold A
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

end Body

end BoundaryArea.Eight
end

/-! ## WallPatch -/
/-! 任一环境坐标图的完整边界参数片，允许参数域为空。 -/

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
local instance wallPatchTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem Fermi ExitCoordinates
local notation "φ" => extChartAt I8
local notation "E" => Space 8
variable [Nonempty ((I8).boundary M)] (p : M)

def face (p : M) := wall ⁻¹' (φ p).target

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [Nonempty ((I8).boundary M)] [IsManifold I8 3 M] in
theorem face_open : IsOpen (face p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : Tendsto wall (𝓝 x) (𝓝[range I8] (wall x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨wall.continuous.continuousAt,Eventually.of_forall wall_range⟩
  exact ht (extChartAt_target_mem_nhdsWithin_of_mem (I:=I8) (x:=p) hx)

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [Nonempty ((I8).boundary M)] in
theorem face_valued (z : Space 7) (hz : z ∈ face p) :
    (φ p).symm (wall z) ∈ (I8).boundary M := by
  rw [wall_chart ((φ p).map_target hz),(φ p).right_inv hz]
  exact wall_zero z

def surfaceMap (p : M) (z : Space 7) : (I8).boundary M := by
  classical
  exact if hz : z ∈ face p then ⟨(φ p).symm (wall z),face_valued p z hz⟩
    else Classical.arbitrary _

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_val {z} (hz : z ∈ face p) :
    (surfaceMap p z:M) = (φ p).symm (wall z) := by simp [surfaceMap,hz]

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_source {z} (hz : z ∈ face p) :
    (surfaceMap p z:M) ∈ (φ p).source := by
  rw [surface_val p hz]
  exact (φ p).map_target hz

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_coord {z} (hz : z ∈ face p) : φ p (surfaceMap p z:M) = wall z := by
  rw [surface_val p hz,(φ p).right_inv hz]

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_image :
    surfaceMap p '' face p = {x : (I8).boundary M | (x:M) ∈ (φ p).source} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact surface_source p hz
  intro hx
  let z := projectWall (φ p (x:M))
  have he : wall z = φ p (x:M) := wall_project ((wall_chart hx).mp x.property)
  have hz : z ∈ face p := by
    change wall z ∈ (φ p).target
    rw [he]
    exact (φ p).map_source hx
  refine ⟨z,hz,Subtype.ext ?_⟩
  rw [surface_val p hz,he,(φ p).left_inv hx]

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_inj : InjOn (surfaceMap p) (face p) := by
  intro a ha b hb he
  have h : wall a = wall b := by rw [← surface_coord p ha,he,surface_coord p hb]
  exact congrArg projectWall h

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_cont : ContinuousOn (surfaceMap p) (face p) := by
  have hc : ContinuousOn (fun z => (surfaceMap p z:M)) (face p) := by
    apply ContinuousOn.congr _ (show EqOn _ ((φ p).symm ∘ wall) (face p) from
      fun _ hz => surface_val p hz)
    intro z hz
    exact ((continuousAt_extChartAt_symm'' (show wall z ∈ (φ p).target from hz)).comp
      wall.continuous.continuousAt).continuousWithinAt
  exact IsInducing.subtypeVal.continuousOn_iff.mpr hc

omit [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem surface_strict {z : Space 7} (hz : z ∈ face p) :
    HasStrictFDerivAt (rawChart (surfaceMap p z) ∘ surfaceMap p)
      ((tangentCoordChange I8 p (surfaceMap p z:M) (surfaceMap p z:M)).comp wall) z := by
  let x := (surfaceMap p z:M)
  have hs : x ∈ (φ p).source := surface_source p hz
  have ht := change_smooth hs (mem_extChartAt_source x)
  have hd := hasFDerivWithinAt_tangentCoordChange ⟨hs,mem_extChartAt_source x⟩
  have he : φ p x = wall z := surface_coord p hz
  rw [he] at ht hd
  have h₃ : ContDiffAt ℝ 3 ((φ x ∘ (φ p).symm) ∘ wall) z := by
    rw [← contDiffWithinAt_univ]
    exact ht.comp z wall.contDiff.contDiffWithinAt (fun a _ => wall_range a)
  have h := h₃.hasStrictFDerivAt' (hd.comp_hasFDerivAt z wall.hasFDerivAt
    (Eventually.of_forall wall_range)) (by norm_num)
  apply h.congr_of_eventuallyEq
  filter_upwards [(face_open p).mem_nhds hz] with y hy
  exact congrArg (φ x) (surface_val p hy).symm

end Body

end BoundaryArea.Eight
end

/-! ## IntegrateFace -/
/-! 在任意环境坐标图上核对诱导边界测度。 -/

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
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance faceIntegralTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem Fermi ExitCoordinates MetricVolume
local notation "φ" => extChartAt I8
local notation "E" => Space 8
variable [Nonempty ((I8).boundary M)] (hc : (height8.boundaryForm M).lower 1)
variable (p : M)

include hc in
theorem face_frames :
    Density.Frames (surfaceMap p) (face p) (fun z => minor (metricIn I8 p) (wall z)) := by
  intro z hz
  let x := surfaceMap p z
  let A := (tangentCoordChange I8 p (x:M) (x:M)).comp wall
  have hd : HasStrictFDerivAt (rawChart x ∘ surfaceMap p) A z := surface_strict p hz
  have hf := (surface_cont p).continuousAt ((face_open p).mem_nhds hz)
  obtain ⟨L,hl,he⟩ := model_orth hc referenceDir x
  obtain ⟨P,hs,hq,T,ht⟩ := target_coordinates hc referenceDir x
  have h : HasStrictFDerivAt (P ∘ surfaceMap p) (T.comp A) z := by
    apply (T.hasStrictFDerivAt.comp z hd).congr_of_eventuallyEq
    filter_upwards [hf.eventually ht] with v hv
    exact hv.symm
  have h' : HasFDerivAt ((L ∘ rawChart x) ∘ surfaceMap p)
      (L.toContinuousLinearMap.comp A) z :=
    L.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨P,T.comp A,hs,hq,h,fun i l => ?_⟩
  have h₁ := wall_metric (x:=x) (p:=p) (surface_source p hz)
  have hx : φ p (x:M) = wall z := surface_coord p hz
  rw [hx] at h₁
  change minor (metricIn I8 p) (wall z) i l = _
  rw [← h₁]
  exact (he _ _).trans (chart_inner (a:=surfaceMap p) (z:=z) hl hq rfl hf h' h.hasFDerivAt
    (ExitProjection.axis i) (ExitProjection.axis l))

omit [Nonempty ((I8).boundary M)] [IsRiemannianManifold I8 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem minor_pos {x : M} (hx : x ∈ (φ p).source) :
    0 < (minor (metricIn I8 p) (φ p x)).det := by
  have hp := (positive_on_chart hx).self_of_nhdsWithin (mem_range_self _)
  rw [minor_formula hp]
  exact mul_pos (up_pos hp height8.nonzero) (gram_positive hx)

variable [MeasurableSpace M] [BorelSpace M]

include hc in
theorem integral_face {a : (I8).boundary M → ℝ} (ha : Measurable a) :
    (∫ y in {x : (I8).boundary M | (x:M) ∈ (φ p).source}, a y ∂Density.mass ((I8).boundary M)) =
      ∫ z in face p, Real.sqrt (minor (metricIn I8 p) (wall z)).det * a (surfaceMap p z) ∂volume := by
  have hp (z) (hz : z ∈ face p) : 0 < (minor (metricIn I8 p) (wall z)).det := by
    rw [← surface_coord p hz]
    exact minor_pos p (surface_source p hz)
  obtain ⟨F,hF,h⟩ := Density.parametrized (face_open p) (surface_cont p) (surface_inj p)
    hp (face_frames hc p)
  rw [← surface_image p]
  exact Coordinates.integral (m:=7) (by simpa using Density.euclidean) hF h ha

end Body

end BoundaryArea.Eight
end
