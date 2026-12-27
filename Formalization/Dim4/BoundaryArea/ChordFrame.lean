import BoundaryArea.SegmentVelocity

/-! 整条闭弦的平行正交标架与真实径向曲率矩阵。允许指定起点横向基。 -/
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

variable {γ : ℝ → M} {L t : ℝ}

local instance framePathTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

structure ChordFrame (γ : ℝ → M) (L : ℝ) where
  length : 0 < L
  unit : UnitSegment γ L
  inside : MapsTo γ (Ioo 0 L) ((I4).interior M)
  vec : Fin 4 → ∀ s, TangentSpace I4 (γ s)
  tangent : ∀ s, vec 0 s = curveVelocity I4 γ (Icc 0 L) s
  actual : ∀ s ∈ Ioo 0 L, vec 0 s = mfderiv 𝓘(ℝ) I4 γ s 1
  parallel : ∀ i, ∀ s ∈ Icc 0 L, ParallelAt I4 γ (Icc 0 L) (vec i) s
  ortho : ∀ s ∈ Icc 0 L, Orthonormal ℝ (fun i => vec i s)

theorem frame_of_initial (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (e : Fin 3 → TangentSpace I4 (γ 0))
    (ho : Orthonormal ℝ (Fin.cons (curveVelocity I4 γ (Icc 0 L) 0) e :
      Fin 4 → TangentSpace I4 (γ 0))) :
    ∃ F : ChordFrame γ L, ∀ i : Fin 3, F.vec i.succ 0 = e i := by
  let V := curveVelocity I4 γ (Icc 0 L)
  obtain ⟨hp,_,hv⟩ := segment_velocity hc hl hu hi
  choose X hx hx' using fun i => transport_segment hc hl hu hi (e i)
  let B : Fin 4 → ∀ s, TangentSpace I4 (γ s) := Fin.cons V X
  have hb (i : Fin 4) (s) (hs : s ∈ Icc 0 L) : ParallelAt I4 γ (Icc 0 L) (B i) s := by
    cases i using Fin.cases with
    | zero => exact hp s hs
    | succ i => simpa only [B,Fin.cons_succ] using hx' i s hs
  have h₀ (i : Fin 4) : B i 0 = (Fin.cons (V 0) e : Fin 4 → TangentSpace I4 (γ 0)) i := by
    cases i using Fin.cases <;> simp [B,hx]
  have horth (s) (hs : s ∈ Icc 0 L) : Orthonormal ℝ (fun i => B i s) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have h := trace_pairing (fun t ht => segment_model hc hl hu hi (t:=t) ht) hu.cont hi
      (trace_of_parallel (hb i)) (trace_of_parallel (hb j)) hs
    rw [h₀,h₀] at h
    exact h.trans (orthonormal_iff_ite.mp ho i j)
  exact ⟨⟨hl,hu,hi,B,fun _ => rfl,hv,hb,horth⟩,fun i => by simpa only [Fin.cons_succ] using h₀ i.succ⟩

theorem frame_on_segment (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M)) :
    Nonempty (ChordFrame γ L) := by
  haveI : FiniteDimensional ℝ (TangentSpace I4 (γ 0)) :=
    FiniteDimensional.of_injective (coframe I4 (γ 0)).toLinearEquiv.toLinearMap (coframe I4 (γ 0)).injective
  have hd : Module.finrank ℝ (TangentSpace I4 (γ 0)) = 3 + 1 :=
    (coframe I4 (γ 0)).toLinearEquiv.finrank_eq.trans (by simp)
  obtain ⟨e,he⟩ := complete_direction ((segment_velocity hc hl hu hi).2.1 0
    (left_mem_Icc.mpr hl.le)) hd
  exact ⟨(frame_of_initial hc hl hu hi e he).choose⟩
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

variable {γ : ℝ → M} {L t : ℝ}

local instance sectionTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordFrame
variable (b : ChordFrame γ L)

def K (s : ℝ) : Mat 3 := fun i j =>
  inner ℝ (operator I4 (γ s) (b.vec 0 s) (b.vec j.succ s)) (b.vec i.succ s)

omit [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
theorem represents (ht : t ∈ Icc 0 L) : (ofMetric I4 M).represents (γ t) (b.K t) :=
  ⟨fun i => b.vec i t,b.ortho t ht,fun _ _ => rfl⟩

omit [IsRiemannianManifold I4 M] in
theorem symmetric (ht : t ∈ Icc 0 L) : (b.K t)ᵀ = b.K t :=
  matrix_sym (b.represents ht)

omit [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
theorem trace_nonneg (hr : RicciSign I4 M) (ht : t ∈ Icc 0 L) : 0 ≤ (b.K t).trace :=
  Curvature.trace hr (b.represents ht)

end ChordFrame

theorem Hits.frame {p x : (I4).boundary M} {A : Polar (Space 4) p} {u : Dir}
    (h : Hits A.toFlow u x) (hc : (height4.boundaryForm M).lower 1) :
    Nonempty (ChordFrame (fun s => A.F (s • (u:Space 4))) (2*half (p,x))) := by
  rw [Shot.length_eq]
  exact frame_on_segment hc h.1 h.unit fun _ hs =>
    (beam_inside (A:=A) (θ:=u) (wall_short hc) h.1 h.2.1 hs).2

variable [CompactSpace M]

theorem regular_frame (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M) (u : Dir) (hu : u ∈ regularDirs (exitMatrix hc c) p) :
    Nonempty (ChordFrame (fun s => (polarAt hc c p).F (s • (u:Space 4)))
      (2*half (p,landing hc c (exitMatrix hc c) p u))) :=
  ((naturalCoordinates hc c).actual_hit hc c p hu).frame hc
end BoundaryArea.Four
end
