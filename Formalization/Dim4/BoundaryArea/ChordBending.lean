import BoundaryArea.ParabolicBending

/-! 沿最短弦任意坐标片上的实际二次扰动，证明时间速度及能量密度二阶导数等于指标型。 -/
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

namespace ChordJacobi
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

def components (p : M) (t : ℝ) (u : Coeff 3) : Space 4 :=
  alongChart I4 γ p (fun s => d.lift s u) t

def speed (p : M) (t : ℝ) := alongChart I4 γ p (d.vec 0) t

def raw (g : Space 4 → Form (Space 4)) (p : M) (t : ℝ) (u z : Coeff 3) :=
  d.components p t z - gamma g (extChartAt I4 p (γ t)) (d.speed p t) (d.components p t u)

def density (g : Space 4 → Form (Space 4)) (p : M) (t : ℝ) (u z : Coeff 3) :=
  bendValue g (extChartAt I4 p (γ t)) (d.speed p t) (d.components p t u) (d.raw g p t u z)

end ChordJacobi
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

local instance bendMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ChordJacobi
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

theorem density_second (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I4 p).source)
    (he : EqOn g (metricIn I4 p) (range I4)) (hg : MetricAt g (extChartAt I4 p (γ t)))
    (u z : Coeff 3) :
    HasDerivAt (deriv (d.density g p t u z)) (d.v.squareTerm t u z) 0 := by
  have hm : extChartAt I4 p (γ t) ∈ range I4 := mem_range_self _
  have hz := along_inner (X:=fun s => d.lift s z) (Y:=fun s => d.lift s z) hp
  have hr := radial_pair_chart hp (d.vec 0) (fun s => d.lift s u) (fun s => d.lift s u)
  rw [d.pairing ht,← he hm] at hz
  rw [d.radial_action ht,d.pairing ht,← he hm,curvature_extension he (I4).uniqueDiffOn hm hg] at hr
  have h := bend_second hg (d.speed p t) (d.components p t u) (d.raw g p t u z)
  unfold raw at h
  rw [sub_add_cancel] at h
  rw [Variation.squareTerm,d.curvature,hz,hr]
  exact h

end ChordJacobi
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

namespace ChordJacobi
local instance chordRateTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

theorem speed_rate (hc : (height4.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I4 p).source) :
    HasDerivWithinAt (extChartAt I4 p ∘ γ) (d.speed p t) (Icc 0 L) t := by
  have hd := (segment_model hc d.length d.unit d.inside ht).derivative ht
  have hu := uniqueDiffOn_Icc d.length t ht
  have h := curve_change (mem_extChartAt_source (I:=I4) (γ t)) hp
    (d.unit.cont t ht) hd.hasDerivWithinAt
  have he : d.speed p t = derivWithin (extChartAt I4 p ∘ γ) (Icc 0 L) t := by
    unfold speed
    rw [show d.vec 0 = curveVelocity I4 γ (Icc 0 L) from funext d.tangent]
    exact velocity_components hp (d.unit.cont t ht) hu hd
  rw [he]
  exact h.differentiableWithinAt.hasDerivWithinAt

theorem raw_rate (hc : (height4.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I4 p).source)
    (he : EqOn g (metricIn I4 p) (range I4)) (hg : MetricAt g (extChartAt I4 p (γ t)))
    (X : Radial.Field 3) :
    HasDerivWithinAt (fun s => d.components p s (X.y s))
      (d.raw g p t (X.y t) (X.dy t)) (Icc 0 L) t := by
  have h := d.lift_deriv ht (X.diff t) p hp
  have hm : extChartAt I4 p (γ t) ∈ range I4 := mem_range_self _
  rw [(d.speed_rate hc ht hp).derivWithin (uniqueDiffOn_Icc d.length t ht),
    gamma_extension he (I4).uniqueDiffOn hm hg] at h
  exact h

theorem density_velocity (hc : (height4.boundaryForm M).lower 1)
    (ht : t ∈ Icc 0 L) (hp : γ t ∈ (extChartAt I4 p).source)
    (he : EqOn g (metricIn I4 p) (range I4)) (hg : MetricAt g (extChartAt I4 p (γ t)))
    (X : Radial.Field 3) (a : ℝ) :
    HasDerivWithinAt (fun s => bendPos g (extChartAt I4 p (γ s)) (d.components p s (X.y s)) a)
      (bendVel g (extChartAt I4 p (γ t)) (d.speed p t) (d.components p t (X.y t))
        (d.raw g p t (X.y t) (X.dy t)) a) (Icc 0 L) t :=
  bendPos_rate hg (d.speed_rate hc ht hp) (d.raw_rate hc ht hp he hg X) a

end ChordJacobi
end BoundaryArea.Four
end
