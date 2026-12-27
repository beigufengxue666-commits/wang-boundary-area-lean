import BoundaryArea.HeightNormal
import BoundaryArea.ConnectionFour

/-! 标准半空间图中的第二基本形式。
h 向内为正，外法向取负梯度，C = - Hess h / |grad h| 限制在切平面上。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology Submodule ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.Four
open Intrinsic LC Rigidity
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

namespace Height
variable (b : Height I) (x : I.boundary M)

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem zero_height : b.h (extChartAt I (x:M) (x:M)) = 0 := by
  have hp : extChartAt I (x:M) (x:M) ∈ range I := mem_range_self _
  rw [b.model] at hp
  have h₀ : 0 ≤ b.h (extChartAt I (x:M) (x:M)) := hp
  by_contra hne
  have ht : 0 < b.h (extChartAt I (x:M) (x:M)) := lt_of_le_of_ne h₀ (Ne.symm hne)
  have hi : (x:M) ∈ I.interior M := by
    change extChartAt I (x:M) (x:M) ∈ interior (range I)
    rw [b.model,mem_interior_iff_mem_nhds]
    exact (b.h.continuous.continuousAt.eventually (eventually_gt_nhds ht)).mono fun _ h => h.le
  have hm : I.boundary M ⊆ (I.interior M)ᶜ := by rw [ModelWithCorners.compl_interior]
  exact hm x.property hi

theorem tangent_iff (v : TangentSpace I (x:M)) :
    v ∈ PlaneAt x (b.normal (x:M)) ↔ b.h (coframe I (x:M) v) = 0 := by
  rw [PlaneAt,mem_orthogonal_singleton_iff_inner_right,b.normal_inner,neg_eq_zero,mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (b.raw_ne (x:M))))

def shape (b : Height I) (x : I.boundary M) :
    PlaneAt x (b.normal (x:M)) →ₗ[ℝ] PlaneAt x (b.normal (x:M)) →ₗ[ℝ] ℝ :=
  let U := (coframe I (x:M)).toLinearEquiv.toLinearMap.comp (PlaneAt x (b.normal (x:M))).subtype
  let A := gammaOn (metricIn I (x:M)) (range I) (extChartAt I (x:M) (x:M))
  LinearMap.mk₂ ℝ (fun u v => ‖b.raw (x:M)‖⁻¹ * b.h (A (U u) (U v)))
    (by intro u v w; dsimp only; rw [map_add,map_add,add_apply,map_add,mul_add])
    (by intro a u v; dsimp only; rw [map_smul,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul]; ring)
    (by intro u v w; dsimp only; rw [map_add,map_add,map_add,mul_add])
    (by intro a u v; dsimp only; rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)

theorem shape_eq (u v : PlaneAt x (b.normal (x:M))) :
    b.shape x u v = ‖b.raw (x:M)‖⁻¹ *
      b.h (gammaOn (metricIn I (x:M)) (range I) (extChartAt I (x:M) (x:M))
        (coframe I (x:M) u) (coframe I (x:M) v)) := rfl

variable [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]

theorem shape_symm (u v : PlaneAt x (b.normal (x:M))) :
    b.shape x u v = b.shape x v u := by
  have hp : extChartAt I (x:M) (x:M) ∈ range I := mem_range_self _
  rw [shape_eq,shape_eq,symmetric_on (metricIn_smooth I (x:M)) (positive_in I (x:M))
    I.uniqueDiffOn hp (I.range_subset_closure_interior hp)]

def boundaryForm (b : Height I) (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)] :
    Tensor I M where
  ν := fun p => b.normal (p:M)
  unit := fun p => b.unit (p:M)
  C := b.shape
  symm := fun p => b.shape_symm p
  frame := fun p => b.basis p
  orth := fun p => (b.basis p).orthonormal

end Height

variable [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I M] [CompactSpace M]
    [Nonempty (I.boundary M)] {ι P : Type*} [TopologicalSpace P] [T2Space P] [Countable ι]
    {e : Parametrization (I.boundary M) 3 ι} {c : Dir}
    {b : I.boundary M × I.boundary M → ℝ}

theorem halfSpace4 (z : Height I) (hr : RicciSign I M) (hc : (z.boundaryForm M).lower 1)
    (he : ∀ p, ∃ ρ : Defining (z.boundaryForm M) p, ρ.Extension)
    (s : ∀ p, MetricPaths P c e (z.boundaryForm M).matrix b p)
    (a : ∀ p, LocalConstruction (s p).paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (I.boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 4) 1) :=
  connection4 (z.boundaryForm M) hr hc he s a

end BoundaryArea.Four
