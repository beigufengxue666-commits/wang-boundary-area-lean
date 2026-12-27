import Eight.SurfaceIntegral

/-! 齐次 Neumann 像的正交补中，具有同类势函数代表元时能量为零。 -/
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
local instance energyKernelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

open ExitCoordinates
variable (hc : (height8.boundaryForm M).lower 1)

def speed (u : Potential M) (x : M) :=
  metricIn I8 x (φ x x) (gradCenter u x) (gradCenter u x)

def totalEnergy (u : Potential M) (x : M) :=
  u.val x * lap u.val x + speed u x

def energyField (g : E → Form E) (f : E → ℝ) (z : E) := f z • grad g f z

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
include hc in
theorem continuous_value (u : Potential M) : Continuous u.val := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨g,f,h⟩ := covers_exists hc u y
  apply (h.smooth.continuousAt.comp (continuousAt_extChartAt (I:=I8) y)).congr_of_eventuallyEq
  filter_upwards [h.near] with z hz
  have he := hz.value.eq_of_nhdsWithin (mem_range_self _)
  rw [rep,Function.comp_apply,(φ y).left_inv hz.source] at he
  exact he.symm

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] [IsContMDiffRiemannianBundle I8 3 (Space 8)
      (fun y : M => TangentSpace I8 y)] in
theorem chart_val (h : Covers u p x g f) : f (φ p x) = u.val x := by
  have he := h.value.eq_of_nhdsWithin (mem_range_self _)
  rwa [rep,Function.comp_apply,(φ p).left_inv h.source] at he

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty ((I8).boundary M)] in
theorem energy_chart (h : Covers u p x g f) (hi : x ∈ (I8).interior M) :
    totalEnergy u x = divAt coord (gamma g) (energyField g f) (φ p x) := by
  have k := covers_inside u hi
  have hg := (grad_regular h.atPoint h.smooth).differentiableAt (by norm_num)
  unfold energyField
  rw [tr_div_smul coord (h.smooth.differentiableAt (by norm_num)) hg,
    chart_val h,← grad_eq h.atPoint.pos,← h.div_move k,h.pair k,← h.grad_move k]
  rfl

theorem energy_local (u : Potential M) :
    LocalTest (Test (physical M) id (totalEnergy u) (fun x => u.val x • gradCenter u x)
      (fun x : B => u.val x * normalAt hc u x)) := by
  intro p
  obtain ⟨g,f,h⟩ := covers_exists hc u p
  refine ⟨{x | Covers u p x g f},h.near,?_⟩
  intro a ha hs
  have hs' : ∀ x ∈ tsupport a, Covers u p x g f := fun _ hx => hs hx
  have hu : Continuous (fun x : B => u.val x) := (continuous_value hc u).comp continuous_subtype_val
  refine test_body hc (X:=energyField g f) (ha.of_le ENat.LEInfty.out) hs' ?_
    (fun x hx hi => energy_chart (hs' x hx) hi) ?_ (hu.mul (normal_continuous hc u)) ?_
  · intro x hx
    have hh := hs' x hx
    exact (hh.smooth.of_le (by norm_num)).smul
      ((grad_regular hh.atPoint hh.smooth).of_le (by norm_num))
  · intro x hx hi
    have j := hs' x hx
    rw [energyField,map_smul,chart_val j,← j.grad_move (covers_inside u hi)]
    rfl
  intro b hb
  have k := covers_wall hc u b
  have j := hs' b hb
  change u.val b * wallG hc b (φ (b:M) (b:M)) _ _ = _
  rw [j.outer_move k,j.grad_move k,← j.pair k,energyField,map_smul,smul_eq_mul,chart_val j]


variable [IsManifold I8 ∞ M]

theorem zero_gradient_ae (hn : Homogeneous hc u)
    {y : Sq (physical M)} (he : ∀ᵐ x ∂physical M, y x = u.val x)
    (hy : ∀ z ∈ Problem.image hc (physical_inside (M:=M)),
        (∫ x, y x*z x ∂physical M) = 0) :
    ∀ᵐ x ∂physical M, gradCenter u x = 0 := by
  haveI : IsFiniteMeasure (physical M) := physical_finite
  obtain ⟨ht,_,hi⟩ := test_integral (energy_local hc u)
  have h₀ (b : (I8).boundary M) : normalAt hc u b = 0 :=
    (hn b).eq_of_nhdsWithin (height8.zero_height b)
  simp only [h₀,mul_zero,integral_zero] at hi
  have hl := lap_mem hc (physical_inside (M:=M)) u
  let z := hl.toLp (lap u.val)
  have hz : z ∈ Problem.image hc (physical_inside (M:=M)) := ⟨u,hn,hl.coeFn_toLp.symm⟩
  have h₁ : (∫ x, u.val x * lap u.val x ∂physical M) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hy z hz)
    filter_upwards [he,hl.coeFn_toLp] with x hx hx'
    dsimp only [z]
    rw [hx,hx']
  have hu : MemLp u.val 2 (physical M) :=
    (continuous_value hc u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun x => u.val x * lap u.val x) (physical M) := hu.integrable_mul hl
  have hs : Integrable (speed u) (physical M) := by
    have h₃ := ht.sub hk
    simpa only [Pi.sub_def,totalEnergy,add_sub_cancel_left] using h₃
  have hq : (∫ x, speed u x ∂physical M) = 0 := by
    unfold totalEnergy at hi
    rw [integral_add hk hs,h₁,zero_add] at hi
    exact hi
  have hp : 0 ≤ᵐ[physical M] speed u := by
    filter_upwards [physical_inside (M:=M)] with x hx
    change 0 ≤ speed u x
    by_cases hv : gradCenter u x = 0
    · simp only [speed,hv,map_zero,le_refl]
    exact ((interiorMetric I8 hx).pos.pos _ hv).le
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hp hs).mp hq
  filter_upwards [hzero,physical_inside (M:=M)] with x hz' hx
  by_contra hn'
  exact ((interiorMetric I8 hx).pos.pos _ hn').ne' hz'

end Body


end BoundaryArea.Eight
end
/-! 零能量势函数在每个半球形坐标邻域中为常数。 -/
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
local instance constKernelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

omit [Nonempty ((I8).boundary M)] in
include hc in
theorem chart_ae {P : M → Prop} (hP : ∀ᵐ x ∂physical M, P x) (p : M) :
    ∀ᵐ z ∂volume, z ∈ region p → P ((φ p).symm z) := by
  have h := Measure.ae_smul_measure hP Density.factor
  rw [physical_scaled] at h
  have h₁ := ae_restrict_of_ae (s:=(φ p).source) h
  rw [Measure.restrict_restrict (isOpen_extChartAt_source (I:=I8) p).measurableSet,
    ← region_image p] at h₁
  have hj : ContinuousOn (φ p).symm (region p) := fun _ hz =>
    (continuousAt_extChartAt_symm'' (region_iff.mp hz).1).continuousWithinAt
  have hi : InjOn (φ p).symm (region p) := (φ p).symm.injOn.mono interior_subset
  obtain ⟨hf,hp⟩ := coordinate_frames hc p
  obtain ⟨F,hF,hg⟩ := parametrized isOpen_interior hj hi hp hf
  have he := Coordinates.measured (m:=8) (by simpa using euclidean) hF hg
  simp only [Nat.cast_ofNat] at he
  unfold mass region at h₁
  rw [he] at h₁
  have h₂ := (ae_withDensity_iff hg.mw.ennreal_ofReal).mp (ae_of_ae_map hg.mx.aemeasurable h₁)
  filter_upwards [h₂] with z hz
  intro ht
  rw [← hF ht]
  exact hz (ENNReal.ofReal_pos.mpr (hg.pos z ht)).ne'

omit [Nonempty ((I8).boundary M)] in
include hc in
theorem potential_locally_constant (h₀ : ∀ᵐ x ∂physical M, gradCenter u x = 0) :
    IsLocallyConstant u.val := by
  have hloc (x : M) : ∀ᶠ y in 𝓝 x, u.val y = u.val x := by
    obtain ⟨g,f,h⟩ := covers_exists hc u x
    let z := φ x x
    have h₁ : ∀ᶠ w in 𝓝[S] z, w ∈ (φ x).target ∧ Covers u x ((φ x).symm w) g f :=
      Eventually.and (extChartAt_target_mem_nhdsWithin' h.source)
        ((show Tendsto (φ x).symm (𝓝[S] z) (𝓝 x) from
          (map_extChartAt_symm_nhdsWithin_range' h.source).le).eventually h.near)
    obtain ⟨A,hA,hA'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h₁
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hA
    let U := ball z r ∩ S
    have hz : z ∈ U := ⟨mem_ball_self hr,mem_range_self _⟩
    have ha (w) (hw : w ∈ U) : w ∈ (φ x).target ∧ Covers u x ((φ x).symm w) g f :=
      hA' ⟨hball hw.1,hw.2⟩
    have ho : U ⊆ (φ x).target := fun w hw => (ha w hw).1
    have hv (w) (hw : w ∈ U) : ContDiffAt ℝ 3 f w := by
      have h' := (ha w hw).2.smooth
      rwa [(φ x).right_inv (ho hw)] at h'
    have hu : Convex ℝ U := (convex_ball z r).inter (I8).convex_range
    have hD : ContinuousOn (fderiv ℝ f) U := fun w hw =>
      ((hv w hw).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
    have hZ : fderiv ℝ f =ᵐ[volume.restrict (interior U)] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
        ae_restrict_of_ae (chart_ae hc h₀ x)] with w hw hZ
      have hi : w ∈ region x := interior_mono ho hw
      have hx := (ha w (interior_subset hw)).2
      have hm := (covers_inside u (region_iff.mp hi).2).grad_move hx
      change grad g f (φ x ((φ x).symm w)) =
        tangentCoordChange I8 _ x _ (gradCenter u ((φ x).symm w)) at hm
      have hp := hx.atPoint.pos
      rw [(φ x).right_inv (region_iff.mp hi).1] at hp hm
      rw [hZ hi,map_zero] at hm
      rw [← grad_eq hp,hm,map_zero]
    have hclos : U ⊆ closure (interior U) := by
      intro w hw
      unfold U
      rw [interior_inter,isOpen_ball.interior_eq]
      exact (mem_closure_iff_nhds.mpr fun V hV => by
        obtain ⟨w',⟨h₁',h₂'⟩,h₃'⟩ := mem_closure_iff_nhds.mp
          ((I8).range_subset_closure_interior hw.2) (V ∩ ball z r)
            (inter_mem hV (isOpen_ball.mem_nhds hw.1))
        exact ⟨w',h₁',h₂',h₃'⟩)
    have hD₀ : EqOn (fderiv ℝ f) (fun _ => 0) U :=
      (Measure.eqOn_open_of_ae_eq hZ isOpen_interior (hD.mono interior_subset)
        continuousOn_const).of_subset_closure hD continuousOn_const interior_subset hclos
    have hdiff : DifferentiableOn ℝ f U := fun w hw =>
      ((hv w hw).differentiableAt (by norm_num)).differentiableWithinAt
    have hd (w) (hw : w ∈ U) : fderivWithin ℝ f U w = 0 := by
      have hu' : UniqueDiffWithinAt ℝ U w := by
        rw [show U = S ∩ ball z r from inter_comm _ _]
        exact ((I8).uniqueDiffOn w hw.2).inter (isOpen_ball.mem_nhds hw.1)
      rw [((hv w hw).differentiableAt (by norm_num)).fderivWithin hu']
      exact hD₀ hw
    have ht : ∀ᶠ y in 𝓝 x, φ x y ∈ U := by
      filter_upwards [(continuousAt_extChartAt (I:=I8) x) (ball_mem_nhds z hr)] with y hy
      exact ⟨hy,mem_range_self _⟩
    filter_upwards [h.near,ht] with y hy hy'
    rw [← chart_val hy,← chart_val h]
    exact hu.is_const_of_fderivWithin_eq_zero hdiff hd hy' hz
  intro A
  exact isOpen_iff_mem_nhds.mpr fun x hx => (hloc x).mono fun y hy =>
    show u.val y ∈ A from hy.symm ▸ (show u.val x ∈ A from hx)

end Body


end BoundaryArea.Eight
end
/-! 正交补只需验证 Neumann 势函数代表元的正则性。 -/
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
local instance regularKernelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

open ExitCoordinates
variable [IsManifold I8 ∞ M] [PreconnectedSpace M] (hc : (height8.boundaryForm M).lower 1)

def RegularKernel : Prop :=
  ∀ y : Sq (physical M),
    (∀ z ∈ Problem.image hc (physical_inside (M:=M)), (∫ x, y x*z x ∂physical M) = 0) →
    ∃ u : Potential M, Homogeneous hc u ∧ ∀ᵐ x ∂physical M, y x = u.val x

theorem only_constants_of_regular (h : RegularKernel hc) :
    OnlyConstants (Problem.image hc (physical_inside (M:=M))) := by
  intro y hy
  obtain ⟨u,hn,he⟩ := h y hy
  have hl := potential_locally_constant hc (zero_gradient_ae hc hn he hy)
  obtain ⟨x⟩ := (inferInstance : Nonempty ((I8).boundary M))
  exact ⟨u.val x,he.mono fun z hz => hz.trans (hl.apply_eq_of_preconnectedSpace z x)⟩

end Body


end BoundaryArea.Eight
end
/-! 归一化度量上的正则性条件。 -/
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
local instance rescaleKernelTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem Body
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)] [PreconnectedSpace M]
variable {k : ℝ}

def WeakRegularity (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  RegularKernel hc

theorem density_of_regularity (hc : (height8.boundaryForm M).lower 1)
    (h : WeakRegularity hc) : DensityTest hc := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  exact Body.only_constants_of_regular hc h

def scaledRegularity (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    (hk : 0 < k) : Prop :=
  let hs := Rescale.smooth (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  ∀ hc : (height8.boundaryForm M).lower 1, WeakRegularity hc

theorem spectrum_of_regular (hk : 0 < k) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) (h : scaledRegularity M hk) : scaledSpectrum M hk := by
  apply spectrum_of_density_test hk hr hc
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact fun h' => density_of_regularity h' (h h')


end BoundaryArea.Eight
end