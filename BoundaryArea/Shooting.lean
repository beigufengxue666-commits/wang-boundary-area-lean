import BoundaryArea.MeasurableExit
import BoundaryArea.PolarJacobi

/-! 共同极点下的全局最短射线、可测端点和短段 Jacobi 比较。 -/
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

local instance shootTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance shootThree : IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem shooting4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (p : (I4).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 4) p) (r : ℝ) (F : Flow (Space 4) (p:M)),
      IsPoleBall c f r ∧ IsContinuation c f F ∧
      Measurable (exitPoint F) ∧ SurjOn (exitPoint F) (facing c) ({p}ᶜ : Set ((I4).boundary M)) ∧
      (∀ q : M, (p:M) ≠ q →
        let l := dist (p:M) q
        ∃ θ ∈ facing c, l • (θ:Space 4) ∈ F.D ∧ F.F (l • (θ:Space 4)) = q ∧
          let γ := fun t : ℝ => F.F (t • (θ:Space 4))
          UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I4).interior M) ∧
          ∀ t ∈ Ioo 0 l, InCharts I4 γ (fun s => mfderiv 𝓘(ℝ) I4 γ s 1) t ∧
            MDifferentiableAt 𝓘(ℝ) I4 γ t ∧ ‖mfderiv 𝓘(ℝ) I4 γ t 1‖^2 = 1 ∧
            ContDiffAt ℝ 2 (extChartAt I4 (γ t) ∘ γ) t) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I4 (fun t => F.F (t • (θ:Space 4))) l) (u : Space 4 → Coeff 3),
          l • (θ:Space 4) ∈ F.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, f.G (s • (θ:Space 4)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^3 ∧
          ((b.J l).det = l^3 → ∀ s ∈ Icc 0 l, s • (θ:Space 4) ∈ f.K) := by
  obtain ⟨f,r,h,⟨δ,ha⟩,hs⟩ := polar_jacobi4 hr hc p c
  have hu := f.toFlow.single_of_short ha.1 (wall_short hc)
  let F := hu.globalFlow h.origin_mem
  have hf : IsContinuation c f F := continuation h ha hu
  refine ⟨f,r,F,h,hf,measurable_exit hc,exit_onto hc hf,fun _ hq => hf.chord hc hq,?_⟩
  intro θ hθ
  obtain ⟨ε,hε,hb⟩ := hs θ hθ
  refine ⟨ε,hε,?_⟩
  intro l hl
  obtain ⟨b,u,hd,hp,hm,hj,hk⟩ := hb l hl
  have he (t : ℝ) (ht : t ∈ Ioo 0 l) : F.F (t • (θ:Space 4)) = f.F (t • (θ:Space 4)) := by
    apply hf.agrees
    have ha' := f.star _ hd.1 (t/l) ⟨(div_pos ht.1 hl.1).le,(div_le_one hl.1).mpr ht.2.le⟩
    rwa [smul_smul,div_mul_cancel₀ _ hl.1.ne'] at ha'
  let B : Columns I4 (fun t => F.F (t • (θ:Space 4))) l :=
    ⟨b.length,b.J,b.V,b.W,b.Z,b.K,b.dJ,b.dV,b.dW,b.cZ,b.cK,b.zero,b.speed,
      fun t ht => by rw [he t ht]; exact b.inside t ht,
      fun t ht => by rw [he t ht]; exact b.family t ht⟩
  exact ⟨B,u,by rw [hf.shortest]; exact hf.contains hd.1,hp,hm,hj,hk⟩

end BoundaryArea.Four
