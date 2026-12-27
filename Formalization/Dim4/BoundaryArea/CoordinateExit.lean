import BoundaryArea.AreaWeight

/-! 在真实命中集上构造正则集、导数矩阵和换元图。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

/-- 与极点、出口和最短条件无关的两组坐标。 -/
structure ExitCoordinates (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] where
  src : Dir → OpenPartialHomeomorph Dir (Space 3)
  dst : (I4).boundary M → OpenPartialHomeomorph ((I4).boundary M) (Space 3)
  src_mem : ∀ u, u ∈ (src u).source
  dst_mem : ∀ x, x ∈ (dst x).source
  source_orth : ∀ u, MetricVolume.OrthogonalChart (src u) u
  target_orth : ∀ x, MetricVolume.OrthogonalChart (dst x) x
  smooth : ∀ u, ContDiffAt ℝ 1 (fun a => ((src u).symm a : Space 4)) (src u u)
  project : ∀ x, ∃ T : Space 4 →L[ℝ] Space 3, ∀ᶠ y in 𝓝 x,
    dst x y = T (extChartAt I4 (x:M) (y:M))

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

def endpoint := exitPoint (polarAt hc c p).toFlow

def hitSet := {θ : Dir | Hits (polarAt hc c p).toFlow θ (endpoint hc c p θ)}

def expr (θ : Dir) :=
  e.dst (endpoint hc c p θ) ∘ endpoint hc c p ∘ (e.src θ).symm

def linear (θ : Dir) : Space 3 →L[ℝ] Space 3 :=
  fderiv ℝ (e.expr hc c p θ) (e.src θ θ)

def regularSet : Set Dir := interior {θ : Dir | θ ∈ hitSet hc c p ∧
    (∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p θ) → v = θ) ∧
    (e.linear hc c p θ).det ≠ 0}

open Classical in
def matrixAt (θ : Dir) : Mat 3 :=
  if θ ∈ e.regularSet hc c p then
    LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3))
      (e.linear hc c p θ).toLinearMap
  else 0

theorem det_at (θ : Dir) (hu : θ ∈ e.regularSet hc c p) :
    (e.matrixAt hc c p θ).det = (e.linear hc c p θ).det := by
  rw [matrixAt,if_pos hu,LinearMap.det_toMatrix]

theorem directions : regularDirs (e.matrixAt hc c) p = e.regularSet hc c p := by
  ext u
  change (e.matrixAt hc c p u).det ≠ 0 ↔ _
  by_cases h : u ∈ e.regularSet hc c p
  · rw [e.det_at hc c p u h]
    exact iff_of_true (interior_subset h).2.2 h
  rw [matrixAt,if_neg h,Matrix.det_zero]
  · exact iff_of_false (not_not.mpr rfl) h
  · infer_instance

theorem agrees {u : Dir} (hu : u ∈ regularDirs (e.matrixAt hc c) p) :
    landing hc c (e.matrixAt hc c) p u = endpoint hc c p u := if_pos hu

theorem injective : InjOn (landing hc c (e.matrixAt hc c) p) (regularDirs (e.matrixAt hc c) p) := by
  intro u hu v hv h
  rw [e.agrees hc c p hu,e.agrees hc c p hv] at h
  rw [e.directions hc c p] at hu hv
  apply (interior_subset hv).2.1
  rw [← h]
  exact (interior_subset hu).1

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

theorem expr_smooth {u : Dir} (hu : u ∈ interior (hitSet hc c p)) :
    ContDiffAt ℝ 1 (e.expr hc c p u) (e.src u u) := by
  let X := endpoint hc c p
  let x := X u
  let P := e.src u
  let W := fun a => (P.symm a : Space 4)
  have hx : ∀ v ∈ hitSet hc c p, Hits (polarAt hc c p).toFlow v (X v) := fun _ hv => hv
  have hm := mem_interior_iff_mem_nhds.mp hu
  obtain ⟨B,τ,q,_,_,_,_,_,hq,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hx (interior_subset hu)
  obtain ⟨T,hT⟩ := e.project x
  have hX : ContinuousAt X u := ((polarAt_full hc c p).hit_continuous hc hx).continuousAt hm
  have hl : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 4) := congrArg Subtype.val hl
  have hq' : ContDiffAt ℝ 1 q (W (P u)) := hw.symm ▸ hq
  have h₁ : ContDiffAt ℝ 1 (T ∘ (q ∘ W)) (P u) :=
    T.contDiff.contDiffAt.comp _ (hq'.comp _ (e.smooth u))
  apply h₁.congr_of_eventuallyEq
  have hs : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hl] at ht
  rw [nhdsWithin_eq_nhds.mpr hm] at he
  filter_upwards [hs.eventually he,hs.eventually (hX.eventually hT)] with y hy hy'
  exact hy'.trans (congrArg T hy.2.2.symm)

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)

theorem exit_chart {u : Dir} (hu : u ∈ regularDirs (e.matrixAt hc c) p) :
    Nonempty (MetricVolume.Charts (Space 3) (landing hc c (e.matrixAt hc c) p)
      u |(e.matrixAt hc c p u).det|) := by
  let f := landing hc c (e.matrixAt hc c) p
  let P := e.src u
  let Q := e.dst (endpoint hc c p u)
  let L := e.linear hc c p u
  have hu' : u ∈ e.regularSet hc c p := by rwa [← e.directions hc c p]
  have hm : regularDirs (e.matrixAt hc c) p ∈ 𝓝 u := by
    rw [e.directions hc c p]
    exact isOpen_interior.mem_nhds hu'
  have hh : u ∈ interior (hitSet hc c p) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hu'] with v hv
    exact (interior_subset hv).1
  have h₀ : f u = endpoint hc c p u := e.agrees hc c p hu
  have hd : L.det ≠ 0 := (interior_subset hu').2.2
  let A := (LinearMap.equivOfDetNeZero L.toLinearMap hd).toContinuousLinearEquiv
  have ha : HasStrictFDerivAt (e.expr hc c p u) (A : Space 3 →L[ℝ] Space 3) (P u) :=
    (e.expr_smooth hc c p hh).hasStrictFDerivAt le_rfl
  have hq : f u ∈ Q.source := by rw [h₀]; exact e.dst_mem _
  have ho : MetricVolume.OrthogonalChart Q (f u) := by rw [h₀]; exact e.target_orth _
  refine ⟨⟨P,Q,A,e.src_mem _,hq,e.source_orth _,ho,?_,?_⟩⟩
  · apply ha.congr_of_eventuallyEq
    have hn : P.symm ⁻¹' regularDirs (e.matrixAt hc c) p ∈ 𝓝 (P u) := by
      apply (P.continuousAt_symm (P.map_source (e.src_mem u))).preimage_mem_nhds
      rwa [P.left_inv (e.src_mem u)]
    filter_upwards [hn] with y hy
    exact congrArg Q (e.agrees hc c p (u:=P.symm y) hy).symm
  · rw [e.det_at hc c p u hu']
    rfl

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance realExitTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : Type*} [TopologicalSpace P]
  {hc : (height4.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M)

structure Remaining (P : Type*) [TopologicalSpace P] (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (p : (I4).boundary M) where
  slices : Slices P (finiteCharts M) p (landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p)
  along : ∀ θ ∈ regularDirs (e.matrixAt hc c) p,
    FramedChord (polarAt hc c p) (landing hc c (e.matrixAt hc c) p θ) θ
      (e.matrixAt hc c p θ)
      (cosine hc c (e.matrixAt hc c) (p,landing hc c (e.matrixAt hc c) p θ))

def toInput (h : e.Remaining P hc c p) : ChartInput P hc c (e.matrixAt hc c) p :=
  ⟨e.injective hc c p,fun _ hu => e.exit_chart hc c p hu,h.slices,h.along⟩

end ExitCoordinates

theorem area_from_exit4 [Nonempty ((I4).boundary M)] [T2Space P] (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower 1) (e : ExitCoordinates M)
    (d : ∀ p, e.Remaining P hc c p)
    (a : ∀ p, LocalConstruction (e.toInput (d p)).regularData.toMetricPaths.paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_charts4 hr hc (fun p => e.toInput (d p)) a

end BoundaryArea.Four
end
