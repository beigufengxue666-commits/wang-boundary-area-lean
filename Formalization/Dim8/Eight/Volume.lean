import Eight.Final
import Eight.DensityFormula
import Eight.Problem
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! ## BodyMass -/
/-! 八维体积的正规化和 Gram 行列式。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight.Body
open LC Intrinsic Rigidity Angle Radial MetricVolume Module

def axis (i : Fin 8) : Space 8 := PiLp.basisFun 2 ℝ (Fin 8) i

theorem axis_orth : Orthonormal ℝ axis := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [axis,PiLp.inner_apply,PiLp.basisFun_apply,eq_comm]

theorem axis_gram (L : Space 8 →L[ℝ] Space 8) (i j : Fin 8) :
    let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 8))
        (PiLp.basisFun 2 ℝ (Fin 8)) L.toLinearMap
    inner ℝ (L (axis i)) (L (axis j)) = (Dᵀ * D) i j := by
  intro D
  rw [PiLp.inner_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm,RCLike.inner_apply]
  simp [D,axis,LinearMap.toMatrix_apply]

variable {X : Type*} [MetricSpace X] {U : Set (Space 8)} {j : Space 8 → X}
    {g : Space 8 → Mat 8}
abbrev flat : Measure (Space 8) := μH[(finrank ℝ (Space 8) : ℝ)]
def factor : ℝ≥0 := Measure.addHaarScalarFactor volume flat

theorem factor_pos : 0 < factor := by
  unfold factor flat
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume flat

theorem euclidean : (volume : Measure (Space 8)) = factor • μH[(8:ℝ)] := by
  have h : (volume : Measure (Space 8)) = factor • flat := by
    unfold factor flat
    exact Measure.isAddLeftInvariant_eq_smul volume flat
  simpa only [flat,show finrank ℝ (Space 8) = 8 by simp [Space],Nat.cast_ofNat] using h

def mass (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measure X := factor • μH[(8:ℝ)]

def density (A : Mat 8) : ℝ := Real.sqrt A.det

theorem jacobian {A : Mat 8} (L : Space 8 →L[ℝ] Space 8)
    (h : ∀ i j, A i j = inner ℝ (L (axis i)) (L (axis j))) :
    density A = |L.det| := by
  let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 8))
    (PiLp.basisFun 2 ℝ (Fin 8)) L.toLinearMap
  have he : A = Dᵀ * D := Matrix.ext fun i j => (h i j).trans (axis_gram L i j)
  rw [density,he,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  exact congrArg abs (LinearMap.det_toMatrix _ _)

theorem source_chart (x : Space 8) : OrthogonalChart id x := by
  refine ⟨continuousAt_id,fun K hk => ⟨univ,univ_mem,?_⟩⟩
  intro y _ z _
  have h := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=z)) (show 1 ≤ (K:ℝ) from hk.le)
  exact ⟨h,h⟩

def Frames (j : Space 8 → X) (U : Set (Space 8)) (g : Space 8 → Mat 8) : Prop :=
  ∀ x ∈ U, ∃ (Q : OpenPartialHomeomorph X (Space 8)) (L : Space 8 →L[ℝ] Space 8),
    j x ∈ Q.source ∧ OrthogonalChart Q (j x) ∧ HasStrictFDerivAt (Q ∘ j) L x ∧
      ∀ i l, g x i l = inner ℝ (L (axis i)) (L (axis l))

theorem coordinates {x : Space 8} {w : ℝ} (h : Frames j U g) (hx : x ∈ U)
    (hw : density (g x) = w) (hp : 0 < w) :
    Nonempty (MetricVolume.Charts (Space 8) j x w) := by
  obtain ⟨Q,L,hq,ho,hd,he⟩ := h x hx
  have h₁ : |L.det| = w := (jacobian L he).symm.trans hw
  have h₂ : LinearMap.det L.toLinearMap ≠ 0 := abs_pos.mp (h₁.symm ▸ hp : 0 < |L.det|)
  let T := (LinearMap.equivOfDetNeZero L.toLinearMap h₂).toContinuousLinearEquiv
  exact ⟨OpenPartialHomeomorph.refl _,Q,T,mem_univ x,hq,source_chart x,ho,hd,h₁⟩
variable [MeasurableSpace X] [BorelSpace X]
theorem parametrized (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hp : ∀ x ∈ U, 0 < (g x).det) (h : Frames j U g) :
    ∃ F : Space 8 → X, EqOn F j U ∧
      RegularMap (Space 8) F (U.indicator fun x => density (g x)) U := by
  classical
  let F := U.piecewise j (fun _ => j 0)
  let w := U.indicator (fun x => density (g x))
  have hf : EqOn F j U := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hc := hj.congr hf
  have h₀ : ∀ x ∈ U, 0 < w x := fun x hx => by
    rw [show w x = density (g x) from indicator_of_mem hx _]
    exact Real.sqrt_pos.mpr (hp x hx)
  have h₁ : Frames F U g := by
    intro x hx
    obtain ⟨Q,L,hq,hn,hd,he⟩ := h x hx
    refine ⟨Q,L,by rwa [hf hx],by rwa [hf hx],hd.congr_of_eventuallyEq ?_,he⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Function.comp_apply,hf hy]
  have h₂ : ∀ x ∈ U, Nonempty (MetricVolume.Charts (Space 8) F x (w x)) :=
    fun x hx => coordinates h₁ hx (indicator_of_mem hx (fun z => density (g z))).symm (h₀ x hx)
  refine ⟨F,hf,ho,fun x hx => indicator_of_notMem hx _,h₀,⟨j 0,?_⟩,
    weight_of_charts ho hc h₀ h₂,hc,?_,h₂⟩
  · intro x hx
    simp [F,hx]
  · intro a ha b hb h'
    rw [hf ha,hf hb] at h'
    exact hi ha hb h'
end BoundaryArea.Eight.Body
end

/-! ## TransferMass -/
/-! 统一维数的参数片测度和实值积分换元。 -/
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 32768
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial MetricVolume Module
namespace Coordinates
variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {U : Set (Space m)} {j F : Space m → X}
    {d : Space m → ℝ} {c : ℝ≥0}

theorem measured (hc : (volume : Measure (Space m)) = c • μH[(m:ℝ)])
    (hF : EqOn F j U) (h : RegularMap (Space m) F (U.indicator d) U) :
    (c • (μH[(m:ℝ)] : Measure X)).restrict (j '' U) =
      Measure.map F (volume.withDensity fun x => ENNReal.ofReal (U.indicator d x)) := by
  have he := h.differential.change.image (m:=m) (by simp [Space]) h.mx h.mw.ennreal_ofReal
  rw [← hF.image_eq,Measure.restrict_smul,he,hc]
  change (c:ℝ≥0∞) • _ = Measure.map F
    (((c:ℝ≥0∞) • (μH[(m:ℝ)] : Measure (Space m))).withDensity _)
  rw [withDensity_smul_measure,Measure.map_smul]

theorem integral (hc : (volume : Measure (Space m)) = c • μH[(m:ℝ)])
    (hF : EqOn F j U) (h : RegularMap (Space m) F (U.indicator d) U)
    {a : X → ℝ} (ha : Measurable a) :
    (∫ x in j '' U, a x ∂(c • (μH[(m:ℝ)] : Measure X))) =
      ∫ z in U, d z * a (j z) ∂volume := by
  rw [measured hc hF h,integral_map h.mx.aemeasurable ha.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.mw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator h.op.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  by_cases hz : z ∈ U
  · rw [ENNReal.toReal_ofReal (h.pos z hz).le,smul_eq_mul,indicator_of_mem hz,
      indicator_of_mem hz,hF hz]
  simp only [indicator_of_notMem hz,ENNReal.ofReal_zero,ENNReal.toReal_zero,zero_smul]

end Coordinates
end BoundaryArea.Eight
end

/-! ## BodyVolume -/
/-! 用七维面积的同一比例归一化体积。仅在开内部取体积分。 -/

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
local instance volTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Module
variable [MeasurableSpace M] [BorelSpace M]

def physical (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [MeasurableSpace M] [BorelSpace M] : Measure M :=
  (Density.factor⁻¹ • mass M).restrict ((I8).interior M)

theorem finite_eight : IsFiniteMeasure (μH[(8:ℝ)] : Measure M) := by
  haveI : IsContinuousRiemannianBundle (Space 8) (fun x : M => TangentSpace I8 x) := by
    obtain ⟨g,hg,hi⟩ := (volTwo (M:=M)).exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  haveI : IsLocallyFiniteMeasure (μH[(8:ℝ)] : Measure M) := by
    constructor
    intro x
    obtain ⟨r,hr,K,_,hk⟩ := chart_lipschitz I8 x
    let φ := extChartAt I8 x
    let V := ball (φ x) r ∩ range I8
    have ht : φ.symm '' V ∈ 𝓝 x := by
      filter_upwards [extChartAt_source_mem_nhds (I:=I8) x,
        (continuousAt_extChartAt (I:=I8) x).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hv
      exact ⟨φ y,⟨hv,mem_range_self _⟩,φ.left_inv hy⟩
    refine ⟨_,ht,?_⟩
    apply lt_of_le_of_lt (hk.hausdorffMeasure_image_le (show (0:ℝ) ≤ 8 by norm_num))
    apply ENNReal.mul_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
    have hb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_left
    have h := hb.isCompact_closure.measure_lt_top (μ:=μH[(finrank ℝ (Space 8):ℝ)])
    apply lt_of_le_of_lt (measure_mono subset_closure)
    simpa [Space] using h
  infer_instance

theorem physical_finite : IsFiniteMeasure (physical M) := by
  haveI := finite_eight (M:=M)
  unfold physical mass
  infer_instance

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [CompactSpace M] [IsRiemannianManifold I8 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem physical_inside : ∀ᵐ y ∂physical M, y ∈ (I8).interior M :=
  ae_restrict_mem (open_inside I8 M).measurableSet

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [CompactSpace M] [IsRiemannianManifold I8 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 3 M] in
theorem physical_scaled : Density.factor • physical M = (mass M).restrict ((I8).interior M) := by
  rw [physical,Measure.restrict_smul,smul_smul,mul_inv_cancel₀ Density.factor_pos.ne',one_smul]

end Body

end BoundaryArea.Eight
end

/-! ## InteriorCoordinates -/
/-! 内部的欧氏正交坐标。利用距离双边估计核对密度。 -/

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
local instance bodyTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Module MetricVolume
local notation "φ" => extChartAt I8
local notation "E" => Space 8

omit [IsRiemannianManifold I8 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem normalized (x : M) :
    ∃ L : E ≃L[ℝ] E, ∀ v w, metricIn I8 x (φ x x) (L v) (L w) = inner ℝ v w := by
  haveI : FiniteDimensional ℝ (TangentSpace I8 x) :=
    FiniteDimensional.of_injective (coframe I8 x).toLinearEquiv.toLinearMap (coframe I8 x).injective
  let A := ((stdOrthonormalBasis ℝ (TangentSpace I8 x)).reindex
    (finCongr (Height.tangent_dim I8 x))).repr
  refine ⟨A.symm.toContinuousLinearEquiv.trans (coframe I8 x),?_⟩
  intro v w
  exact (metric_center I8 x (A.symm v) (A.symm w)).trans (A.symm.inner_map_map v w)

theorem orthogonal (hc : (height8.boundaryForm M).lower 1) {x : M} (hi : x ∈ (I8).interior M)
    (L : E ≃L[ℝ] E) (hl : ∀ v w, metricIn I8 x (φ x x) (L v) (L w) = inner ℝ v w) :
    ∃ P : OpenPartialHomeomorph M E, x ∈ P.source ∧ OrthogonalChart P x ∧
      ⇑P = L.symm ∘ φ x := by
  let T := L.symm ∘ φ x
  have ho : OrthogonalChart T x := by
    refine ⟨L.symm.continuous.continuousAt.comp (continuousAt_extChartAt _),?_⟩
    intro K hK
    have hk : 1 < (K:ℝ) := by exact_mod_cast hK
    obtain ⟨U,hu,_,h⟩ := chart_between (wall_short hc) x L
      (fun v => (hl v v).trans (real_inner_self_eq_norm_sq v)) hk
    exact ⟨U,hu,h⟩
  have hop (U : Set M) (hu : U ∈ 𝓝 x) : T '' U ∈ 𝓝 (T x) := by
    unfold T
    rw [Set.image_comp]
    apply L.symm.toHomeomorph.isOpenMap.image_mem_nhds
    have hn := mem_interior_iff_mem_nhds.mp (interior_chart (mem_extChartAt_source x) hi)
    rw [← nhdsWithin_eq_nhds.mpr hn]
    have ht : Tendsto (φ x).symm (𝓝[range I8] (φ x x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range (I:=I8) x).le
    filter_upwards [ht hu,extChartAt_target_mem_nhdsWithin (I:=I8) x] with y hy hy'
    exact ⟨_,hy,(φ x).right_inv hy'⟩
  obtain ⟨P,hP,hf⟩ := orthogonal_local ho hop
  exact ⟨P,hP,by rw [hf]; exact ho,hf⟩

omit [IsRiemannianManifold I8 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem derivative_in {p x : M}
    (hp : x ∈ (φ p).source) (hx : x ∈ (I8).interior M) :
    HasStrictFDerivAt (φ x ∘ (φ p).symm) (tangentCoordChange I8 p x x) (φ p x) := by
  have hn := mem_interior_iff_mem_nhds.mp (interior_chart hp hx)
  exact ((change_smooth hp (mem_extChartAt_source _)).contDiffAt hn).hasStrictFDerivAt'
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,mem_extChartAt_source _⟩).hasFDerivAt hn)
    (by norm_num)

theorem frame_at (hc : (height8.boundaryForm M).lower 1) {p x : M}
    (hp : x ∈ (φ p).source) (hx : x ∈ (I8).interior M) :
    ∃ (Q : OpenPartialHomeomorph M E) (D : E →L[ℝ] E),
      x ∈ Q.source ∧ OrthogonalChart Q x ∧
      HasStrictFDerivAt (Q ∘ (φ p).symm) D (φ p x) ∧
      Function.Injective D ∧
      ∀ i j, Neumann.gram Problem.coord (metricIn I8 p (φ p x)) i j =
        inner ℝ (D (axis i)) (D (axis j)) := by
  obtain ⟨L,hL⟩ := normalized x
  obtain ⟨Q,hQ,ho,he⟩ := orthogonal hc hx L hL
  let T := tangentCoordChange I8 p x x
  let D := L.symm.toContinuousLinearMap.comp T
  have hd : Function.Injective T := by
    have ht (v : E) : tangentCoordChange I8 x p x (T v) = v :=
      (tangentCoordChange_comp (I:=I8) (w:=p) (x:=x) (y:=p) (z:=x) (v:=v)
        ⟨⟨hp,mem_extChartAt_source _⟩,hp⟩).trans (tangentCoordChange_self (I:=I8) (v:=v) hp)
    exact Function.LeftInverse.injective ht
  refine ⟨Q,D,hQ,ho,?_,L.symm.injective.comp hd,?_⟩
  · rw [he]
    exact L.symm.toContinuousLinearMap.hasStrictFDerivAt.comp _ (derivative_in hp hx)
  intro i j
  change metricIn I8 p (φ p x) (axis i) (axis j) =
    inner ℝ (L.symm (T (axis i))) (L.symm (T (axis j)))
  rw [← hL,L.apply_symm_apply,L.apply_symm_apply]
  exact metric_change hp (mem_extChartAt_source _) _ _

end Body

end BoundaryArea.Eight
end
