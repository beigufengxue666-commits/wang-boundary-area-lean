import BoundaryArea.AreaFour

/-! 统一三维面积的归一化及正则参数片上的 Gram 行列式公式。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
abbrev flat : Measure (Space 3) := μH[(finrank ℝ (Space 3) : ℝ)]
def factor : ℝ≥0 := Measure.addHaarScalarFactor volume flat

theorem factor_pos : 0 < factor := by
  unfold factor flat
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume flat

theorem euclidean : (volume : Measure (Space 3)) = factor • μH[(3:ℝ)] := by
  have h : (volume : Measure (Space 3)) = factor • flat := by
    unfold factor flat
    exact Measure.isAddLeftInvariant_eq_smul volume flat
  simpa only [flat,show finrank ℝ (Space 3) = 3 by simp [Space],Nat.cast_ofNat] using h

def mass (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measure X := factor • μH[(3:ℝ)]

def density (A : Mat 3) : ℝ := Real.sqrt A.det

theorem jacobian {A : Mat 3} (L : Space 3 →L[ℝ] Space 3)
    (h : ∀ i j, A i j = inner ℝ (L (axis i)) (L (axis j))) :
    density A = |L.det| := by
  let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 3))
    (PiLp.basisFun 2 ℝ (Fin 3)) L.toLinearMap
  have he : A = Dᵀ * D := Matrix.ext fun i j => (h i j).trans (axis_gram L i j)
  rw [density,he,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  exact congrArg abs (LinearMap.det_toMatrix _ _)

theorem source_chart (x : Space 3) : OrthogonalChart id x := by
  refine ⟨continuousAt_id,fun K hk => ⟨univ,univ_mem,?_⟩⟩
  intro y _ z _
  have h := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=z)) (show 1 ≤ (K:ℝ) from hk.le)
  exact ⟨h,h⟩

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
def Frames (j : Space 3 → X) (U : Set (Space 3)) (g : Space 3 → Mat 3) : Prop :=
  ∀ x ∈ U, ∃ (Q : OpenPartialHomeomorph X (Space 3)) (L : Space 3 →L[ℝ] Space 3),
    j x ∈ Q.source ∧ OrthogonalChart Q (j x) ∧ HasStrictFDerivAt (Q ∘ j) L x ∧
      ∀ i l, g x i l = inner ℝ (L (axis i)) (L (axis l))

theorem coordinates {x : Space 3} {w : ℝ} (h : Frames j U g) (hx : x ∈ U)
    (hw : density (g x) = w) (hp : 0 < w) :
    Nonempty (MetricVolume.Charts (Space 3) j x w) := by
  obtain ⟨Q,L,hq,ho,hd,he⟩ := h x hx
  have h₁ : |L.det| = w := (jacobian L he).symm.trans hw
  have h₂ : LinearMap.det L.toLinearMap ≠ 0 := abs_pos.mp (h₁.symm ▸ hp : 0 < |L.det|)
  let T := (LinearMap.equivOfDetNeZero L.toLinearMap h₂).toContinuousLinearEquiv
  exact ⟨OpenPartialHomeomorph.refl _,Q,T,mem_univ x,hq,source_chart x,ho,hd,h₁⟩

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
variable [MeasurableSpace X] [BorelSpace X]

theorem parametrized (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hp : ∀ x ∈ U, 0 < (g x).det) (h : Frames j U g) :
    ∃ F : Space 3 → X, EqOn F j U ∧
      RegularMap (Space 3) F (U.indicator fun x => density (g x)) U := by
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
  have h₂ : ∀ x ∈ U, Nonempty (MetricVolume.Charts (Space 3) F x (w x)) :=
    fun x hx => coordinates h₁ hx (indicator_of_mem hx (fun z => density (g z))).symm (h₀ x hx)
  refine ⟨F,hf,ho,fun x hx => indicator_of_notMem hx _,h₀,⟨j 0,?_⟩,
    weight_of_charts ho hc h₀ h₂,hc,?_,h₂⟩
  · intro x hx
    simp [F,hx]
  · intro a ha b hb h'
    rw [hf ha,hf hb] at h'
    exact hi ha hb h'

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem integral (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hp : ∀ x ∈ U, 0 < (g x).det) (h : Frames j U g) :
    mass X (j '' U) = ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (g x).det) ∂volume := by
  obtain ⟨F,hf,d⟩ := parametrized ho hj hi hp h
  have he := d.differential.change.image (m:=3) (by simp [Space]) d.mx d.mw.ennreal_ofReal
  have ha := congrArg (fun μ : Measure X => μ univ) he
  dsimp only at ha
  rw [Measure.restrict_apply_univ,Measure.map_apply d.mx MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at ha
  have h₁ : (fun x => ENNReal.ofReal (U.indicator (fun y => density (g y)) x)) =
      U.indicator (fun y => ENNReal.ofReal (Real.sqrt (g y).det)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx,density]
    · simp [hx]
  change μH[(3:ℝ)] (F '' U) = ∫⁻ x, ENNReal.ofReal (U.indicator (fun y => density (g y)) x)
      ∂μH[(3:ℝ)] at ha
  rw [h₁,lintegral_indicator ho.measurableSet,Set.EqOn.image_eq hf] at ha
  rw [mass,Measure.smul_apply,ha,euclidean,Measure.restrict_smul,lintegral_smul_measure]

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
theorem sphere_coordinates (x : Dir) :
    ∃ (P : OpenPartialHomeomorph Dir (Space 3)) (T : Space 4 →L[ℝ] Space 3),
      x ∈ P.source ∧ OrthogonalChart P x ∧ ∀ y : Dir, P y = T (y:Space 4) := by
  haveI := dim_four
  let L : Plane x ≃ₗᵢ[ℝ] Space 3 :=
    ((stdOrthonormalBasis ℝ (Plane x)).reindex (finCongr (plane_dim (m:=3) x))).repr
  let f := L ∘ Angle.drop x
  have ho : OrthogonalChart f x := by
    refine ⟨L.continuous.continuousAt.comp (cap_orthogonal x).1,fun K hK => ?_⟩
    obtain ⟨U,hU,hu⟩ := (cap_orthogonal x).2 K hK
    refine ⟨U,hU,fun y hy z hz => ?_⟩
    simpa only [f,Function.comp_apply,L.isometry.dist_eq] using hu y hy z hz
  have hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) := by
    intro U hU
    rw [show f = L ∘ Angle.drop x from rfl,image_comp]
    exact L.toHomeomorph.isOpenMap.image_mem_nhds (drop_open_at x U hU)
  obtain ⟨P,hx,hP⟩ := orthogonal_local ho hop
  let H : Space 4 →L[ℝ] Space 4 :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ (x:Space 4)).smulRight (x:Space 4)
  let T := L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Plane x).orthogonalProjection.comp H)
  refine ⟨P,T,hx,by rw [hP]; exact ho,?_⟩
  intro y
  have he : H y = (Angle.drop x y : Space 4) := by
    change (y:Space 4) - inner ℝ (x:Space 4) (y:Space 4) • (x:Space 4) =
        (y:Space 4) - inner ℝ (y:Space 4) (x:Space 4) • (x:Space 4)
    rw [real_inner_comm]
  rw [hP]
  change L (Angle.drop x y) = L ((Plane x).orthogonalProjection (H y))
  rw [he,Submodule.orthogonalProjection_mem_subspace_eq_self]

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
def gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Space 3 → V) : Mat 3 :=
  fun i l => inner ℝ (D (axis i)) (D (axis l))

theorem subtype_orth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set Y} (x : S) :
    OrthogonalChart (fun y : S => (y:Y)) x := by
  refine ⟨continuous_subtype_val.continuousAt,fun K hk => ⟨univ,univ_mem,?_⟩⟩
  intro y _ z _
  have h := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=z)) (show 1 ≤ (K:ℝ) from hk.le)
  exact ⟨h,h⟩

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
/-- 球面上任意无重叠正则参数片的密度。 -/
theorem sphere_density {j : Space 3 → Dir} {A : Space 3 → Space 3 →L[ℝ] Space 4}
    (ho : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hd : ∀ x ∈ U, HasStrictFDerivAt (fun z => (j z:Space 4)) (A x) x)
    (hp : ∀ x ∈ U, 0 < (gram (A x)).det) :
    mass Dir (j '' U) = ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (gram (A x)).det) ∂volume := by
  apply integral (g:=fun x => gram (A x)) ho hj hi hp
  intro x hx
  obtain ⟨P,T,hs,hq,he⟩ := sphere_coordinates (j x)
  have h : HasStrictFDerivAt (P ∘ j) (T.comp (A x)) x := by
    apply (T.hasStrictFDerivAt.comp x (hd x hx)).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (he (j z)).symm
  refine ⟨P,T.comp (A x),hs,hq,h,fun i l => ?_⟩
  exact chart_inner (subtype_orth (j x)) hq (a:=j) (z:=x) rfl
    (hj.continuousAt (ho.mem_nhds hx)) (hd x hx).hasFDerivAt h.hasFDerivAt _ _

end Density
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
open MetricVolume Module
namespace Density
open ExitProjection
variable {X : Type*} [MetricSpace X] {U : Set (Space 3)} {j : Space 3 → X}
    {g : Space 3 → Mat 3}
theorem factor_real (S : Set X) [MeasurableSpace X] [BorelSpace X] :
    (mass X S).toReal = (factor:ℝ) * (μH[(3:ℝ)] S).toReal := by
  rw [mass,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul]
  rfl

theorem scale {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace X] [BorelSpace X] {k : ℝ} (hk : 0 < k)
    (e : X ≃ Y) (he : ∀ x y, dist (e x) (e y) = k * dist x y) (S : Set X) :
    mass Y (e '' S) = ENNReal.ofReal k ^ 3 * mass X S := by
  have h := Rescale.area_scale e hk he 3 S
  norm_num only [Nat.cast_ofNat] at h
  rw [mass,mass,Measure.smul_apply,Measure.smul_apply,h,ENNReal.smul_def,
    ENNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem scale_gram {B : Mat 3} {k : ℝ} (hk : 0 < k) :
    Real.sqrt (k^2 • B).det = k^3 * Real.sqrt B.det := by
  rw [Matrix.det_smul,Fintype.card_fin]
  rw [show (k^2)^3 = (k^3)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end Density
end BoundaryArea.Four
end
