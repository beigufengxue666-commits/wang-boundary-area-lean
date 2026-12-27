import BoundaryArea.SegmentJacobi

/-! 从闭弦初值解到实际切丛中的法 Jacobi 场，含单侧协变导数。 -/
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

local instance chordJacobiTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

/-- 整条弦上从径向曲率求解的初值问题。 -/
structure ChordJacobi (γ : ℝ → M) (L : ℝ) extends ChordFrame γ L where
  v : Variation 3 L
  curvature : v.K = toChordFrame.K

theorem ChordFrame.jacobi (b : ChordFrame γ L) (hc : (height4.boundaryForm M).lower 1) :
    ∃ d : ChordJacobi γ L, d.toChordFrame = b := by
  obtain ⟨v,hv⟩ := variation_of_curvature b.length (b.K_smooth hc) (fun _ ht => b.symmetric ht)
  exact ⟨⟨b,v,hv⟩,rfl⟩

theorem regular_jacobi [CompactSpace M] (hc : (height4.boundaryForm M).lower 1) (c : Dir)
    (p : (I4).boundary M) (u : Dir) (hu : u ∈ regularDirs (exitMatrix hc c) p) :
    Nonempty (ChordJacobi (fun s => (polarAt hc c p).F (s • (u:Space 4)))
      (2*half (p,landing hc c (exitMatrix hc c) p u))) := by
  obtain ⟨b⟩ := regular_frame hc c p u hu
  obtain ⟨d,_⟩ := b.jacobi hc
  exact ⟨d⟩
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frame_ext {e : Fin 4 → E} (ho : Orthonormal ℝ e)
    (hd : Module.finrank ℝ E = 4) {x y : E}
    (h : ∀ i, inner ℝ x (e i) = inner ℝ y (e i)) : x = y := by
  have hs : Submodule.span ℝ (range e) = ⊤ :=
    ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hd])
  have he : ∀ z ∈ Submodule.span ℝ (range e), inner ℝ (x-y) z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; rw [inner_sub_left,h,sub_self]
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul _ _ _ ha => rw [inner_smul_right,ha,mul_zero]
  rw [hs] at he
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp (he _ trivial))

end BoundaryArea.LC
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
    {γ : ℝ → M} {L t : ℝ}

namespace ChordFrame
variable (b : ChordFrame γ L)

def lift (s : ℝ) (u : Coeff 3) : TangentSpace I4 (γ s) :=
  ∑ i : Fin 3, u i • b.vec i.succ s

theorem normal (ht : t ∈ Icc 0 L) (u : Coeff 3) :
    inner ℝ (b.lift t u) (b.vec 0 t) = 0 := by
  have ho := orthonormal_iff_ite.mp (b.ortho t ht)
  unfold lift
  rw [sum_inner]
  simp only [real_inner_smul_left,ho,Fin.succ_ne_zero,if_false,mul_zero,Finset.sum_const_zero]

theorem coord (ht : t ∈ Icc 0 L) (u : Coeff 3) (i : Fin 3) :
    inner ℝ (b.lift t u) (b.vec i.succ t) = u i := by
  have ho := orthonormal_iff_ite.mp (b.ortho t ht)
  unfold lift
  rw [sum_inner]
  simp [real_inner_smul_left,ho]

theorem pairing (ht : t ∈ Icc 0 L) (u w : Coeff 3) :
    inner ℝ (b.lift t u) (b.lift t w) = u ⬝ᵥ w := by
  change inner ℝ (b.lift t u) (∑ i : Fin 3, w i • b.vec i.succ t) = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,b.coord ht,mul_comm]

theorem lift_neg (u : Coeff 3) : b.lift t (-u) = - b.lift t u := by simp [lift]

end ChordFrame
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
    {γ : ℝ → M} {L t : ℝ}

namespace ChordFrame
variable (b : ChordFrame γ L)

/-- 右端属于 γ(t) 处的实际切空间。在两端都按闭区间取导数。 -/
def HasCovDeriv (γ : ℝ → M) (L : ℝ) (X : ∀ s, TangentSpace I4 (γ s))
    (t : ℝ) (w : TangentSpace I4 (γ t)) : Prop :=
  ∀ p : M, γ t ∈ (extChartAt I4 p).source →
    HasDerivWithinAt (alongChart I4 γ p X)
      ((trivAt I4 p).continuousLinearMapAt ℝ (γ t) w -
        gammaOn (metricIn I4 p) (range I4) (extChartAt I4 p (γ t))
          (derivWithin (extChartAt I4 p ∘ γ) (Icc 0 L) t) (alongChart I4 γ p X t)) (Icc 0 L) t

theorem lift_deriv (ht : t ∈ Icc 0 L) {y : ℝ → Coeff 3} {z : Coeff 3}
    (hy : HasDerivAt y z t) :
    HasCovDeriv γ L (fun s => b.lift s (y s)) t (b.lift t z) := by
  intro p hp
  have h := HasDerivWithinAt.fun_sum (u:=Finset.univ) fun (i : Fin 3) _ =>
    (hasDerivAt_pi.mp hy i).hasDerivWithinAt.smul (b.parallel i.succ t ht p hp)
  simp only [alongChart,Finset.sum_add_distrib,smul_neg,Finset.sum_neg_distrib] at h
  unfold alongChart
  simp only [lift,map_sum,map_smul,sub_eq_add_neg]
  rw [add_comm]
  exact h

end ChordFrame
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

variable {γ : ℝ → M} {L t : ℝ}

local instance jacActualTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordFrame
variable (b : ChordFrame γ L)

theorem radial_action (ht : t ∈ Icc 0 L) (u : Coeff 3) :
    operator I4 (γ t) (b.vec 0 t) (b.lift t u) = b.lift t (b.K t *ᵥ u) := by
  have hd : Module.finrank ℝ (TangentSpace I4 (γ t)) = 4 :=
    (coframe I4 (γ t)).toLinearEquiv.finrank_eq.trans (by simp)
  apply frame_ext (b.ortho t ht) hd
  intro i
  cases i using Fin.cases with
  | zero => rw [b.normal ht,operator_sym,radial_zero,inner_zero_left]
  | succ i =>
    rw [b.coord ht]
    unfold lift
    rw [map_sum,sum_inner]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,real_inner_smul_left,mul_comm]
    rfl

end ChordFrame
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

variable {γ : ℝ → M} {L t : ℝ}

local instance jacSecondTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordJacobi
open ChordFrame
variable (d : ChordJacobi γ L)

def field (u : Coeff 3) (s : ℝ) := d.lift s (d.v.J s *ᵥ u)
def rate (u : Coeff 3) (s : ℝ) := d.lift s (d.v.V s *ᵥ u)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem initial (u : Coeff 3) : d.field u 0 = 0 ∧ d.rate u 0 = d.lift 0 u := by
  simp [field,rate,d.v.zero,d.v.speed,lift]

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem transverse (ht : t ∈ Icc 0 L) (u : Coeff 3) :
    inner ℝ (d.field u t) (curveVelocity I4 γ (Icc 0 L) t) = 0 := by
  rw [← d.tangent t]
  exact d.normal ht _

theorem equation (ht : t ∈ Icc 0 L) (u : Coeff 3) :
    HasCovDeriv γ L (d.field u) t (d.rate u t) ∧
    HasCovDeriv γ L (d.rate u) t
      (-(operator I4 (γ t) (curveVelocity I4 γ (Icc 0 L) t) (d.field u t))) := by
  refine ⟨d.lift_deriv ht ((d.v.dJ t).action u),?_⟩
  have h := d.lift_deriv ht ((d.v.dV t).action u)
  rw [d.v.ode t ht,d.curvature,neg_mulVec,← mulVec_mulVec,lift_neg,← d.radial_action ht] at h
  rw [← d.tangent t]
  exact h

end ChordJacobi
end BoundaryArea.Four
end
