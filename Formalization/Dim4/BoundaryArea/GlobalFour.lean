import BoundaryArea.Continuation
import BoundaryArea.SegmentGeodesic

/-! 给定极点和同一内法向坐标，在整个最短向量域构造端点映射，覆盖流形的每个点。 -/
noncomputable section
set_option maxHeartbeats 1900000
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

local instance globalTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem IsContinuation.origin_chart {r : ℝ} (h : IsContinuation c f F) (b : IsPoleBall c f r) :
    ∃ (g : Space 4 → Space 4) (L : Space 4 ≃L[ℝ] Space 4) (u : M → Space 4),
      HasStrictFDerivAt g (L : Space 4 →L[ℝ] Space 4) 0 ∧
      ∀ᶠ z in 𝓝[F.D] (0:Space 4), g z = u (F.F z) := by
  obtain ⟨g,L,u,hg,hu⟩ := f.originChart
  rw [b.2.1] at hu
  refine ⟨g,L,u,hg,?_⟩
  rw [h.shortest]
  filter_upwards [h.near, (eventually_nhdsWithin_iff.mp hu).filter_mono
    (nhdsWithin_le_nhds (s:=F.T))] with z hz he
  rw [h.agrees hz]
  exact he hz

variable [CompactSpace M]

theorem global_flow4 (hc : (height4.boundaryForm M).lower 1) (p : (I4).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 4) p) (r : ℝ) (F : Flow (Space 4) (p:M)),
      IsPoleBall c f r ∧ IsContinuation c f F ∧ F.F '' F.D = univ := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I4 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  have hb := height_bent hc p he hg
  obtain ⟨R,a⟩ := d.radius L he height4.model (height4.zero_height p) hb hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height4.model hL
  have h := ball_of_radius he hL ha A hs
  obtain ⟨δ,hδ⟩ := capture_of_radius he hL ha A hd' hb
  have hu := f.toFlow.single_of_short hδ.1 (wall_short hc)
  let F := hu.globalFlow h.origin_mem
  have hF : IsContinuation c f F := continuation h hδ hu
  refine ⟨f,r,F,h,hF,?_⟩
  rw [hF.shortest]
  apply eq_univ_of_forall
  intro q
  by_cases hq : (p:M) = q
  · exact ⟨0,hF.contains h.origin_mem,F.origin.trans hq⟩
  obtain ⟨γ,h₀,h₁,hγ,_⟩ := unit_segment (wall_short hc) hq
  obtain ⟨θ,_,ht,hf⟩ := hF.realizes (dist_pos.mpr hq) γ hγ h₀
  exact ⟨_,ht,(hf _ (right_mem_Icc.mpr dist_nonneg)).trans h₁⟩

theorem IsContinuation.chord (h : IsContinuation c f F) (hc : (height4.boundaryForm M).lower 1)
    {q : M} (hq : (p:M) ≠ q) :
    let l := dist (p:M) q
    ∃ θ ∈ facing c, l • (θ:Space 4) ∈ F.D ∧ F.F (l • (θ:Space 4)) = q ∧
      let γ := fun t : ℝ => F.F (t • (θ:Space 4))
      UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I4).interior M) ∧
      ∀ t ∈ Ioo 0 l, InCharts I4 γ (fun s => mfderiv 𝓘(ℝ) I4 γ s 1) t ∧
        MDifferentiableAt 𝓘(ℝ) I4 γ t ∧ ‖mfderiv 𝓘(ℝ) I4 γ t 1‖^2 = 1 ∧
        ContDiffAt ℝ 2 (extChartAt I4 (γ t) ∘ γ) t := by
  obtain ⟨γ,h₀,h₁,hγ,hi⟩ := unit_segment (wall_short hc) hq
  obtain ⟨θ,hθ,ht,hf⟩ := h.realizes (dist_pos.mpr hq) γ hγ h₀
  let σ := fun t : ℝ => F.F (t • (θ:Space 4))
  have hu : UnitSegment σ (dist (p:M) q) := by
    intro s hs t ht'
    unfold σ
    rw [hf s hs,hf t ht']
    exact hγ s hs t ht'
  have hm : MapsTo σ (Ioo 0 (dist (p:M) q)) ((I4).interior M) := by
    intro t ht'
    unfold σ
    rw [hf t (Ioo_subset_Icc_self ht')]
    exact hi ht'
  refine ⟨θ,hθ,by rwa [h.shortest],(hf _ (right_mem_Icc.mpr dist_nonneg)).trans h₁,hu,hm,?_⟩
  exact fun _ h' => segment_geodesic hu h' hm

end BoundaryArea.Four
