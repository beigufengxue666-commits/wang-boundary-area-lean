import BoundaryArea.PullExtension

/-! 四维全局极坐标。端点覆盖流形，拉回在最短域的每一点都有局部公式。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance wholeTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

structure FullPolar (c : Dir) (P : Polar (Space 4) p) : Prop where
  localDisk : ∃ (f : Polar (Space 4) p) (r : ℝ), IsPoleBall c f r ∧
    IsContinuation c f P.toFlow ∧ EqOn P.G f.G f.T
  onto : P.F '' P.toFlow.D = univ
  metric : ∀ z ∈ P.toFlow.D, Represents I4 P.F P.toFlow.D P.G z

variable [CompactSpace M]

theorem full_of_disk {r δ : ℝ} {g : Space 4 → Form (Space 4)} {B : Space 4 → Space 4}
    (h : IsPoleBall c f r) (a : Captures c f δ) (hd : DiskData f r g B)
    (hc : (height4.boundaryForm M).lower 1) :
    ∃ P : Polar (Space 4) p, FullPolar c P ∧ IsContinuation c f P.toFlow ∧ EqOn P.G f.G f.T := by
  have hu := f.toFlow.single_of_short a.1 (wall_short hc)
  obtain ⟨P,hF,_,_,he,hm⟩ := hd.globalize (continuation h a hu) h hc
  refine ⟨P,⟨⟨f,r,h,hF,he⟩,?_,hm⟩,hF,he⟩
  rw [hF.shortest]
  apply eq_univ_of_forall
  intro q
  by_cases hq : (p:M) = q
  · exact ⟨0,hF.contains h.origin_mem,P.origin.trans hq⟩
  obtain ⟨γ,h₀,h₁,hγ,_⟩ := unit_segment (wall_short hc) hq
  obtain ⟨θ,_,ht,hf⟩ := hF.realizes (dist_pos.mpr hq) γ hγ h₀
  exact ⟨_,ht,(hf _ (right_mem_Icc.mpr dist_nonneg)).trans h₁⟩

/-- 极坐标由带指定轴的法圆盘延拓。保留零点处的实际导数以便比较反向弦。 -/
def WithOrigin (c : Dir) (A : Polar (Space 4) p) : Prop :=
  ∃ (B : Space 4 → Space 4) (L : Space 4 ≃L[ℝ] Space 4),
    Seed I4 A.toFlow B ∧ HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0 ∧
    (∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) ∧
    ∀ z, inner ℝ z (c:Space 4) = ‖height4.raw (p:M)‖⁻¹ * height4.h (L z)

theorem normalized_polar4 (hc : (height4.boundaryForm M).lower 1)
    (p : (I4).boundary M) (c : Dir) :
    ∃ P : Polar (Space 4) p, FullPolar c P ∧ WithOrigin c P := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I4 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  have hb := height_bent hc p he hg
  obtain ⟨R,a⟩ := d.radius L he height4.model (height4.zero_height p) hb hL
  obtain ⟨r,A,hs⟩ := a.covers
  have h := ball_of_radius he hL ha A hs
  obtain ⟨δ,hδ⟩ := capture_of_radius he hL ha A hd' hb
  obtain ⟨P,hP,hF,_⟩ := full_of_disk h hδ (disk_data A he hL) hc
  refine ⟨P,hP,d.map L,L,(disk_data A he hL).seed hF,(d.strict L).hasFDerivAt,?_,ha⟩
  intro u v
  have hm : extChartAt I4 (p:M) (p:M) ∈ range I4 := mem_range_self _
  rw [← he hm]
  exact hL u v

theorem global_polar4 (hc : (height4.boundaryForm M).lower 1)
    (p : (I4).boundary M) (c : Dir) :
    ∃ P : Polar (Space 4) p, FullPolar c P := by
  obtain ⟨P,hP,_⟩ := normalized_polar4 hc p c
  exact ⟨P,hP⟩

end BoundaryArea.Four
end

/-! 同一个全局极坐标上的测地线、可测出口及短段 Jacobi 比较。 -/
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

local instance fullShootTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance fullShootThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem polar_shooting4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (p : (I4).boundary M) (c : Dir) :
    ∃ (P : Polar (Space 4) p) (r : ℝ), FullPolar c P ∧
      Measurable (exitPoint P.toFlow) ∧ SurjOn (exitPoint P.toFlow) (facing c) ({p}ᶜ : Set ((I4).boundary M)) ∧
      (∀ q : M, (p:M) ≠ q →
        let l := dist (p:M) q
        ∃ θ ∈ facing c, l • (θ:Space 4) ∈ P.toFlow.D ∧ P.F (l • (θ:Space 4)) = q ∧
          let γ := fun t : ℝ => P.F (t • (θ:Space 4))
          UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I4).interior M) ∧
          ∀ t ∈ Ioo 0 l, InCharts I4 γ (fun s => mfderiv 𝓘(ℝ) I4 γ s 1) t ∧
            MDifferentiableAt 𝓘(ℝ) I4 γ t ∧ ‖mfderiv 𝓘(ℝ) I4 γ t 1‖^2 = 1 ∧
            ContDiffAt ℝ 2 (extChartAt I4 (γ t) ∘ γ) t) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I4 (fun t => P.F (t • (θ:Space 4))) l) (u : Space 4 → Coeff 3),
          l • (θ:Space 4) ∈ P.toFlow.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, P.G (s • (θ:Space 4)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^3 ∧
          ((b.J l).det = l^3 → ∀ s ∈ Icc 0 l, s • (θ:Space 4) ∈ P.K) := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(4:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=4) (by decide) p
  have hd' : ContDiffAt ℝ 4 G (extChartAt I4 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg (hd'.of_le (by norm_num))
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨R,a⟩ := d.radius L he height4.model (height4.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height4.model hL
  have h := ball_of_radius he hL ha A hs
  obtain ⟨ρ,k⟩ := capture_of_radius he hL ha A (hd'.of_le (by norm_num)) (height_bent hc p he hg)
  obtain ⟨P,hP,hF,hG⟩ := full_of_disk h k (disk_data A he hL) hc
  refine ⟨P,r,hP,measurable_exit hc,exit_onto hc hF,fun _ hq => hF.chord hc hq,?_⟩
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
  have hfull (s : ℝ) (hs' : s ∈ Icc 0 l) : s • (θ:Space 4) ∈ P.toFlow.D := by
    rw [hF.shortest]
    exact hF.contains (hmem s hs').1
  have hloc (t : ℝ) (ht : t ∈ Ioo 0 l) : P.F (t • (θ:Space 4)) = f.F (t • (θ:Space 4)) :=
    hF.agrees (hmem t (Ioo_subset_Icc_self ht)).1
  let C : Columns I4 (fun t => P.F (t • (θ:Space 4))) l :=
    ⟨b.length,b.J,b.V,b.W,b.Z,b.K,b.dJ,b.dV,b.dW,b.cZ,b.cK,b.zero,b.speed,
      fun t ht => by rw [hloc t ht]; exact b.inside t ht,
      fun t ht => by rw [hloc t ht]; exact b.family t ht⟩
  have hmetric : ∀ s ∈ Icc 0 l, ∀ y z, P.G (s • (θ:Space 4)) y z = inner ℝ y z +
      ((C.variation.A s *ᵥ projected u y) ⬝ᵥ (C.variation.A s *ᵥ projected u z) -
        projected u y ⬝ᵥ projected u z) := by
    intro s ht y z
    rw [hG (hmem s ht).1]
    exact hm s ht y z
  have hf := columns_flat (f:=P) (θ:=(θ:Space 4)) hr C hp (projected u) hmetric
  refine ⟨C,projected u,hfull l ⟨hl.1.le,le_rfl⟩,hp,hmetric,hf.1,?_⟩
  exact fun hj s ht => ⟨hfull s ht,hf.2 hj s ht⟩

end BoundaryArea.Four
end
