import Eight.ProjectionCore

attribute [local irreducible] Matrix.detRowAlternating

section
set_option maxRecDepth 65536
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable [CompactSpace M]
local instance comparisonWeighted : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

variable [MeasurableSpace M] [BorelSpace M]

theorem inner_slices (hr : RicciSign I8 M) (w : Collar.Weight) : innerSlices hc c p w := by
  obtain ⟨K,hK,hh,h⟩ := levels hc c p hr
  haveI := dim_eight
  haveI := dir_finite (m:=7) c
  have hF := (E₀).actual_map hc c p
  let L := fun v => 2*half (p,X₀ v)
  let D := fun v => |(D₀ p v).det|
  let β := fun v => b₀ (p,X₀ v)
  have hL : Measurable L := by
    have h₀ : Measurable (fun y : (I8).boundary M => 2*half (p,y)) := by
      unfold half
      fun_prop
    exact h₀.comp hF.mx
  have hs : ∀ v, 0 < D v → L v ≤ K*β v := fun v hv => hh v (abs_pos.mp hv)
  have hi : Integrable (fun v => w.val (L v) * D v) (Angle.directions 7 c) := by
    apply weighted_integrable w (b:=β) hK hF.mw hL (fun _ => abs_nonneg _) _ hs
    intro v hv
    have ha := density_inward hc c p v (abs_pos.mp hv) hr
    exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1⟩
  refine ⟨K,hK,footDistance hc c p,hs,fun v hv => foot_slope hc c p v (abs_pos.mp hv),
    (w.meas.comp hL).mul hF.mw,hi,?_⟩
  intro k hk
  filter_upwards [foot_continuous hc,h k hk] with r hcont hr'
  obtain ⟨d⟩ := hr'
  obtain ⟨hm,hi',he⟩ := d.weighted_mass_bound w hcont hr hi
  refine ⟨(d.weightedJac w),hm,hi',he,?_⟩
  intro v
  refine ⟨d.weightedJac_nonneg w v,?_⟩
  intro hd hl
  have hv : v ∈ selected hc c p K r :=
    ⟨abs_pos.mp hd,by linarith only [hl,mul_pos hK d.positive]⟩
  have hi₀ := density_inward hc c p v hv.1 hr
  have ht := d.step_spec v hv
  obtain ⟨ha,hc'⟩ := d.distance_bounds v hv
  obtain ⟨hp,hz,hz'⟩ := hit_distance hi₀.1 hi₀.2.1 hi₀.2.2.1 (hh v hv.1) d.positive hl ht.step.1 ht.near ht.depth ha hc'
  refine ⟨d.step v,d.rate v,d.weight v,(d.weight_estimate v hcont hr hv).2.2,
    (d.weight_estimate v hcont hr hv).2.1.le,hp,hz,hz',?_⟩
  unfold Level.weightedJac
  rw [d.foot_distance_eq v hv,d.jac_on v hv]

end ExitCoordinates
end BoundaryArea.Eight
end
end
