import BoundaryArea.Capture
import BoundaryArea.LocalPolar
import BoundaryArea.DirectedData
import BoundaryArea.ColumnsFlat

/-! 从四维几何假设得到同一局部极坐标图上所有严格内向方向的比较与刚性。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 4 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance fanTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance fanThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)

theorem polar_jacobi4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (p : (I4).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 4) p) (r : ℝ), IsPoleBall c f r ∧ (∃ δ, Captures c f δ) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I4 (fun t => f.F (t • (θ:Space 4))) l) (u : Space 4 → Coeff 3),
          l • (θ:Space 4) ∈ f.toFlow.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, f.G (s • (θ:Space 4)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^3 ∧
          ((b.J l).det = l^3 → ∀ s ∈ Icc 0 l, s • (θ:Space 4) ∈ f.K) := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(4:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=4) (by decide) p
  have hd' : ContDiffAt ℝ 4 G (extChartAt I4 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg (hd'.of_le (by norm_num))
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨R,a⟩ := d.radius L he height4.model (height4.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height4.model hL
  refine ⟨f,r,ball_of_radius he hL ha A hs,
    capture_of_radius he hL ha A (hd'.of_le (by norm_num)) (height_bent hc p he hg),?_⟩
  intro θ hθ
  have hu := Angle.unit θ
  change 0 < inner ℝ (θ:Space 4) (c:Space 4) at hθ
  rw [ha] at hθ
  have hv := pos_of_mul_pos_right hθ (by positivity)
  obtain ⟨δ,hδ,hh⟩ := directed_data (p:=p) d L he hd' hL hu hv
  refine ⟨min δ r,⟨lt_min hδ A.pos,min_le_right _ _⟩,?_⟩
  intro l hl
  obtain ⟨b,u,hp,hx,hm⟩ := hh l ⟨hl.1,hl.2.trans (min_le_left _ _)⟩
  have hmem : ∀ s ∈ Icc 0 l, s • (θ:Space 4) ∈ f.toFlow.D := by
    intro s h
    unfold f
    rw [A.shortest]
    refine ⟨?_,hx s h⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1,hu,mul_one]
    exact h.2.trans (hl.2.trans (min_le_right _ _))
  have hf := columns_flat (f:=f) (θ:=(θ:Space 4)) hr b hp (projected u) hm
  refine ⟨b,projected u,hmem l ⟨hl.1.le,le_rfl⟩,hp,hm,hf.1,?_⟩
  exact fun hj s ht => ⟨hmem s ht,hf.2 hj s ht⟩

end BoundaryArea.Four
