import BoundaryArea.RegularImage

/-! 正则出口在两个开集之间是同胚。像稠密且满测，逆映射给出唯一初方向。 -/
noncomputable section
open MeasureTheory Metric Set Module Filter Topology Submodule
open scoped ENNReal NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem surface_pos {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {m : ℕ}
    (he : finrank ℝ Y = m) {U : Set Y} {x : Y} (hu : U ∈ 𝓝 x) :
    0 < μH[(m:ℝ)] U := by
  haveI : (μH[(m:ℝ)] : Measure Y).IsAddHaarMeasure := by rw [← he]; infer_instance
  exact lt_of_lt_of_le (isOpen_interior.measure_pos _ ⟨x,mem_interior_iff_mem_nhds.mpr hu⟩)
    (measure_mono interior_subset)

theorem dense_via_charts {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : S → OpenPartialHomeomorph S (Space 3)) (hp : ∀ x, x ∈ (P x).source)
    (ho : ∀ x, OrthogonalChart (P x) x) {V : Set S}
    (h : ∀ᵐ x ∂surface S, x ∈ V) : Dense V := by
  intro x
  by_contra hx
  obtain ⟨U,hU,hu⟩ := (ho x).2 2 (by norm_num)
  let W := U ∩ (closure V)ᶜ
  have hm : W ∈ 𝓝 x := inter_mem hU (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hw : surface S W = 0 := measure_mono_null
    (show W ⊆ {x | x ∉ V} from fun _ hw hv => hw.2 (subset_closure hv)) (ae_iff.mp h)
  have he : ∀ a ∈ W, ∀ b ∈ W, dist (P x a) (P x b) ≤ (↑(2:ℝ≥0):ℝ) * dist (id a) (id b) :=
    fun a ha b hb => (hu a ha.1 b hb.1).1
  have hg := MetricVolume.compare (m:=3) he
  rw [image_id,show μH[((3:ℕ):ℝ)] W = 0 from hw,mul_zero] at hg
  exact (surface_pos (show finrank ℝ (Space 3) = 3 by simp [Space]) ((P x).image_mem_nhds (hp x) hm)).not_ge hg

end BoundaryArea.Four
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Four
open Intrinsic Angle MetricVolume

theorem regular_homeomorphism {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nonempty X]
    {f : X → Y} {w : X → ℝ} {R : Set X} (h : RegularMap E f w R) (hi : InjOn f R) :
    ∃ P : OpenPartialHomeomorph X Y, P.source = R ∧ P.target = f '' R ∧ ⇑P = f := by
  let e := InjOn.toPartialEquiv f R hi
  have hop : IsOpenMap (R.restrict f) := by
    intro U hU
    have hv : IsOpen ((Subtype.val : R → X) '' U) :=
      h.op.isOpenMap_subtype_val U hU
    have hs : (Subtype.val : R → X) '' U ⊆ R := by
      rintro _ ⟨a,_,rfl⟩
      exact a.property
    rw [show R.restrict f = f ∘ (Subtype.val : R → X) from rfl,image_comp]
    exact h.open_image hv hs
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e h.cf hop h.op,rfl,rfl,rfl⟩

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
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {p : (I4).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M)

theorem exit_homeomorphism :
    ∃ P : OpenPartialHomeomorph Dir ((I4).boundary M),
      P.source = regularDirs (exitMatrix hc c) p ∧ P.target = regularImage hc c p ∧
      ⇑P = landing hc c (exitMatrix hc c) p := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  haveI : Nonempty Dir := ⟨c⟩
  exact regular_homeomorphism ((naturalCoordinates hc c).actual_map hc c p)
    ((naturalCoordinates hc c).injective hc c p)

theorem open_dense_regular : IsOpen (regularImage hc c p) ∧ Dense (regularImage hc c p) := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  let e := naturalCoordinates hc c
  obtain ⟨P,_,ht,_⟩ := exit_homeomorphism hc c p
  exact ⟨ht ▸ P.open_target,dense_via_charts e.dst e.dst_mem e.target_orth (regular_full4 hc c p)⟩

def firstDirection := (exit_homeomorphism hc c p).choose.symm

theorem first_direction_spec {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    firstDirection hc c p x ∈ regularDirs (exitMatrix hc c) p ∧
      ∀ u, Hits (polarAt hc c p).toFlow u x ↔ u = firstDirection hc c p x := by
  let P := (exit_homeomorphism hc c p).choose
  let e := naturalCoordinates hc c
  obtain ⟨hs,ht,hf⟩ := (exit_homeomorphism hc c p).choose_spec
  have hx' : x ∈ P.target := by rwa [show P.target = _ from ht]
  have hu : P.symm x ∈ regularDirs (e.matrixAt hc c) p := hs ▸ P.map_target hx'
  have he : landing hc c (e.matrixAt hc c) p (P.symm x) = x :=
    (congrFun hf (P.symm x)).symm.trans (P.right_inv hx')
  have h := e.actual_hit hc c p hu
  rw [he] at h
  rw [e.agrees hc c p hu] at he
  refine ⟨hu,fun u => ⟨fun ha => ?_,fun hb => hb.symm ▸ h⟩⟩
  rw [e.directions hc c p] at hu
  exact (interior_subset hu).2.1 u (he.symm ▸ ha)

theorem first_direction_continuous {x : (I4).boundary M} (hx : x ∈ regularImage hc c p) :
    ContinuousAt (firstDirection hc c p) x :=
  (exit_homeomorphism hc c p).choose.continuousAt_symm
    (by rwa [(exit_homeomorphism hc c p).choose_spec.2.1])

end BoundaryArea.Four
end
