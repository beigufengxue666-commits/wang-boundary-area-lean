import Eight.ChartIntegral
import Eight.CutVector
import Eight.CutScalar
import Eight.Analytic

/-! ## LocalDiv -/
/-! 坐标散度在半空间内逐点等于加权的几何散度。 -/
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
local instance localizedDivTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {a : M → ℝ} {X : E → E}


omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem localized_divergence [CompactSpace M] (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    (hX : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 X (φ p x)) (z : E) (hz : z ∈ above) :
    coord.tr (fderiv ℝ (localized p g X a) z) =
      (region p).indicator (fun t => volumeDensity coord (metricIn I8 p) t *
        prepared p g X a ((φ p).symm t)) z := by
  rw [above_eq] at hz
  have ht : tsupport a ⊆ (φ p).source := fun _ hy => (hs _ hy).source
  by_cases hn : z ∈ φ p '' tsupport a
  · obtain ⟨x,hx,rfl⟩ := hn
    have h := hs x hx
    have hm := mem_interior_iff_mem_nhds.mp hz
    have h₁ := (φ p).map_source h.source
    have h₂ : φ p x ∈ region p := by
      have h₃ := extChartAt_target_mem_nhdsWithin_of_mem (I:=I8) h₁
      rw [nhdsWithin_eq_nhds.mpr hm] at h₃
      exact mem_interior_iff_mem_nhds.mpr h₃
    have he := localized_on (g:=g) (X:=X) (a:=a) h₁
    rw [nhdsWithin_eq_nhds.mpr hm] at he
    have hd := ((rep_regular ha h.source).contDiffAt hm).differentiableAt (by norm_num)
    rw [indicator_of_mem h₂,he.fderiv_eq,
      tr_weighted coord h.atPoint (gram_at h) ((hX x hx).differentiableAt le_rfl) hd,
      (φ p).left_inv h.source,prepared,indicator_of_mem h.source,fderivWithin_of_mem_nhds hm]
    have hρ : volumeDensity coord g (φ p x) = volumeDensity coord (metricIn I8 p) (φ p x) := by
      unfold volumeDensity
      rw [h.metric (show φ p x ∈ S from mem_range_self _)]
    rw [hρ,rep,Function.comp_apply,(φ p).left_inv h.source]
  have hn' : z ∉ tsupport (localized p g X a) :=
    fun hy => hn ((localized_support ht).2 hy)
  have he : localized p g X a =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn'
  rw [he.fderiv_eq,(hasFDerivAt_const (0:E) z).fderiv,map_zero]
  by_cases hc : z ∈ region p
  · have hn₀ : (φ p).symm z ∉ tsupport a := fun h => hn
      ⟨_,h,(φ p).right_inv (region_iff.mp hc).1⟩
    rw [indicator_of_mem hc,prepared_zero hn₀,mul_zero]
  rw [indicator_of_notMem hc]

variable [Nonempty ((I8).boundary M)]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem localized_normal (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    {N : (I8).boundary M → ℝ}
    (hN : ∀ x : (I8).boundary M, (x:M) ∈ tsupport a →
      N x = g (φ p x) (outer g height8.h (φ p x)) (X (φ p x))) (y : Space 7) :
    -height8.h (localized p g X a (wall y)) =
      (face p).indicator (fun t => Real.sqrt (minor (metricIn I8 p) (wall t)).det *
        (a (surfaceMap p t) * N (surfaceMap p t))) y := by
  by_cases hy : y ∈ face p
  · have ht : wall y ∈ (φ p).target := hy
    let b := surfaceMap p y
    have he : φ p (b:M) = wall y := surface_coord p hy
    rw [localized,indicator_of_mem ht,indicator_of_mem hy,rep,Function.comp_apply,
      ← surface_val p hy,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    by_cases hb : (b:M) ∈ tsupport a
    · have h := hs _ hb
      have hf := flux_density (g:=g) h.atPoint.pos (X (φ p b))
      have hm : minor g (φ p b) = minor (metricIn I8 p) (φ p b) := by
        unfold minor
        rw [h.metric (show φ p b ∈ S from mem_range_self _)]
      rw [hm,← hN b hb,he] at hf
      rw [mul_left_comm (Real.sqrt _) (a _) _,hf,mul_neg]
    · rw [image_eq_zero_of_notMem_tsupport hb,zero_mul,zero_mul,mul_zero,neg_zero]
  rw [indicator_of_notMem hy,localized,indicator_of_notMem
    (show wall y ∉ (φ p).target from hy),map_zero,neg_zero]

end Body


end BoundaryArea.Eight
end

/-! ## StokesBody -/
/-! 体积散度公式在梯度场和 Reilly 场上的两个实例。 -/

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
local instance stokesTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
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
variable {a D : M → ℝ} {X : E → E} {V : M → E} {N : (I8).boundary M → ℝ}

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty ((I8).boundary M)] in
theorem prepared_agrees (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a) (hs : tsupport a ⊆ (φ p).source)
    (hd : ∀ x ∈ tsupport a, x ∈ (I8).interior M → D x = divAt coord (gamma g) X (φ p x))
    (hv : ∀ x ∈ tsupport a, x ∈ (I8).interior M → V x = tangentCoordChange I8 p x x (X (φ p x)))
    (hx : x ∈ (I8).interior M) :
    prepared p g X a x = term id D V a x := by
  change _ = a x * D x + fderivWithin ℝ (rep a x) S (φ x x) (V x)
  by_cases ht : x ∈ tsupport a
  · rw [prepared,indicator_of_mem (hs ht),hd x ht hx,hv x ht hx,
      scalar_move ha (hs ht) (mem_extChartAt_source (I:=I8) x)]
  rw [prepared_zero ht,image_eq_zero_of_notMem_tsupport ht,
    d_zero ht (mem_extChartAt_source _),zero_mul,ContinuousLinearMap.zero_apply,zero_add]

include hc in
theorem test_body (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    (hX : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 X (φ p x))
    (hd : ∀ x ∈ tsupport a, x ∈ (I8).interior M → D x = divAt coord (gamma g) X (φ p x))
    (hv : ∀ x ∈ tsupport a, x ∈ (I8).interior M → V x = tangentCoordChange I8 p x x (X (φ p x)))
    (hn : Continuous N) (hN : ∀ x : B, (x:M) ∈ tsupport a →
      N x = g (φ p x) (outer g height8.h (φ p x)) (X (φ p x))) :
    Test (physical M) id D V N a := by
  have ht : tsupport a ⊆ (φ p).source := fun _ hy => (hs _ hy).source
  have h₁ := prepared_continuous ha hs hX
  have h₂ : Continuous (fun x : (I8).boundary M => a (x:M) * N x) :=
    (ha.continuous.comp continuous_subtype_val).mul hn
  have he : prepared p g X a =ᵐ[physical M] term id D V a := by
    filter_upwards [physical_inside (M:=M)] with x hx
    exact prepared_agrees ha ht hd hv hx
  haveI : IsFiniteMeasure (physical M) := physical_finite
  haveI : CompactSpace B := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  refine ⟨(h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr he,
    h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),?_⟩
  rw [← integral_congr_ae he]
  obtain ⟨hr,hk⟩ := localized_regular ha hs hX
  refine chart_integral hc h₁.measurable h₂.measurable ?_ ?_ hr hk
    (localized_divergence ha hs hX) (localized_normal hs hN)
  · intro x hx
    exact prepared_zero (fun hy => hx (ht hy))
  intro x hx
  change a (x:M) * N x = 0
  rw [image_eq_zero_of_notMem_tsupport (show (x:M) ∉ tsupport a from fun hy => hx (ht hy)),zero_mul]

theorem lap_test (u : Potential M) :
    LocalTest (Test (physical M) id (lap u.val) (gradCenter u) (normalAt hc u)) := by
  intro p
  obtain ⟨g,f,h⟩ := covers_exists hc u p
  refine ⟨{x | Covers u p x g f},h.near,?_⟩
  intro a ha hs
  have hs' : ∀ x ∈ tsupport a, Covers u p x g f := fun _ hx => hs hx
  refine test_body hc (X:=grad g f) (ha.of_le ENat.LEInfty.out) hs'
    (fun x hx => (grad_regular (hs' x hx).atPoint (hs' x hx).smooth).of_le (by norm_num))
    (fun x hx hi => (hs' x hx).div_move (covers_inside u hi))
    (fun x hx hi => (hs' x hx).grad_move (covers_inside u hi)) (normal_continuous hc u) ?_
  intro b hb
  have k := covers_wall hc u b
  have j := hs' b hb
  change wallG hc b (φ (b:M) (b:M)) _ _ = _
  rw [j.outer_move k,j.grad_move k,← j.pair k]

theorem current_test (u : Potential M) :
    LocalTest (Test (physical M) id (bulk u.val) (bulkCenter u) (outward hc u)) := by
  intro p
  obtain ⟨g,f,h⟩ := covers_exists hc u p
  refine ⟨{x | Covers u p x g f},h.near,?_⟩
  intro a ha hs
  have hs' : ∀ x ∈ tsupport a, Covers u p x g f := fun _ hx => hs hx
  refine test_body hc (X:=current coord (gamma g) (grad g f)) (ha.of_le ENat.LEInfty.out) hs'
    (fun x hx => current_regular (hs' x hx).atPoint (hs' x hx).smooth)
    (fun x hx hi => (hs' x hx).bulk_move (covers_inside u hi))
    (fun x hx hi => (hs' x hx).current_move (covers_inside u hi)) (outward_continuous hc u) ?_
  intro b hb
  have k := covers_wall hc u b
  have j := hs' b hb
  change wallG hc b (φ (b:M) (b:M)) _ _ = _
  rw [j.outer_move k,j.current_move k,← j.pair k]

variable [IsManifold I8 ∞ M]

theorem lap_integral (u : Potential M) :
    (∫ y, lap u.val y ∂physical M) = ∫ x, normalAt hc u x ∂surface B :=
  (test_integral (lap_test hc u)).2.2

theorem current_integral (u : Potential M) :
    (∫ y, bulk u.val y ∂physical M) = ∫ x, outward hc u x ∂surface B :=
  (test_integral (current_test hc u)).2.2

def SurfaceParts : Prop :=
  ∀ u : Potential M, Integrable (alongWall hc u) (surface B) ∧ (∫ x, alongWall hc u x ∂surface B) = 0

theorem by_parts_surface (h : SurfaceParts hc) : ByParts hc (physical M) := by
  intro u
  obtain ⟨hi,hj,he⟩ := test_integral (current_test hc u)
  exact ⟨⟨hi,hj,(h u).1,he,(h u).2⟩,lap_integral hc u⟩

end Body


end BoundaryArea.Eight
end

/-! ## Canonical -/
/-! 固定由内蕴度量得到的 Hausdorff 测度，将其余条件单独列明。 -/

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
local instance canonicalTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem Body
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)]

def Canonical (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  Body.SurfaceParts hc ∧ OnlyConstants (Problem.image hc (Body.physical_inside (M:=M)))

theorem canonical_density (hc : (height8.boundaryForm M).lower 1) (h : Canonical hc) :
    DensityProblem hc := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  exact ⟨Body.physical M,Body.physical_inside,Body.physical_finite,
    Body.by_parts_surface hc h.1,h.2⟩

variable {k : ℝ}

def scaledCanonical (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    (hk : 0 < k) : Prop :=
  let hs := Rescale.smooth (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  ∀ hc : (height8.boundaryForm M).lower 1, Canonical hc

theorem spectrum_of_canonical (hk : 0 < k) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) (h : scaledCanonical M hk) : scaledSpectrum M hk := by
  apply spectrum_of_problem hk hr hc
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact fun h' => canonical_density h' (h h')


end BoundaryArea.Eight
end
