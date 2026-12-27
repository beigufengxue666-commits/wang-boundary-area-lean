import BoundaryArea.DepthFoot

/-! 由紧致性得到统一法向估计。沿最短弦求有符号深度的一、二阶单侧导数。 -/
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

local instance comparisonTwoU7 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

variable [IsRiemannianManifold I4 M] [CompactSpace M]

structure Patch (B k : ℝ) (y : M) : Prop where
  src : y ∈ (φ).source
  foot_src : footM y ∈ (φ).source
  foot_wall : footM y ∈ (I4).boundary M
  metric : MetricAt b.g (φ y)
  grad : fderiv ℝ b.d.depth (φ y) = b.g (φ y) (b.d.normalField (φ y))
  unit : b.g (φ y) (b.d.normalField (φ y)) (b.d.normalField (φ y)) = 1
  smooth : ContDiffAt ℝ 2 b.d.depth (φ y)
  smoothFoot : ContDiffAt ℝ 2 b.d.foot (φ y)
  depth : depthM =ᶠ[𝓝 y] b.r
  foot : (fun x => φ (footM x)) =ᶠ[𝓝 y] b.z
  lower : ∀ v, -B * b.g (φ y) v v ≤ hessian b.g b.d.depth (φ y) v v
  upper : ∀ v, hessian b.g b.d.depth (φ y) v v ≤
    -k * (b.g (φ y) v v - (fderiv ℝ b.d.depth (φ y) v)^2)
  expand : ∀ v, fderiv ℝ b.d.depth (φ y) v = 0 →
    (1+k*depthM y)^2 * b.g (φ y) v v ≤
    b.g (φ (footM y)) (fderiv ℝ b.d.foot (φ y) v) (fderiv ℝ b.d.foot (φ y) v)

theorem patches (hc : (height4.boundaryForm M).lower 1) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ B > 0, ∀ᶠ y in 𝓝 (p:M), b.Patch B k y := by
  obtain ⟨B,hB,hl⟩ := b.d.lower
  have ht := continuousAt_extChartAt (I:=I4) (p:M)
  have hs : ∀ᶠ y in 𝓝 (p:M), footM y ∈ (φ).source := by
    have hj : Tendsto b.z (𝓝 (p:M)) (𝓝 x₀) := by
      have hf := b.d.foot_smooth.continuousAt.tendsto.comp ht.tendsto
      rwa [b.d.foot_center] at hf
    have htar : ∀ᶠ z in 𝓝 x₀, z ∈ range I4 → z ∈ (φ).target :=
      eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))
    filter_upwards [b.identify hc,hj.eventually htar] with y hy ha
    have hz : b.z y ∈ range I4 := hy.2.2.1 ▸ (show φ (footM y) ∈ range I4 from mem_range_self _)
    rw [hy.1]
    exact (φ).map_target (ha hz)
  refine ⟨B,hB,?_⟩
  filter_upwards [b.good,hs,ht.eventually b.d.metric.eventually,ht.eventually b.d.gradient,
    ht.eventually hl,ht.eventually (b.d.upper b.curv hk.2),ht.eventually (b.d.expansion b.curv hk),
    eventually_eventually_nhds.mpr (b.identify hc)] with y hy hf hm hg h₁ h₂ h₃ he
  have hu := he.self_of_nhds
  refine ⟨hy.src,hf,hu.2.1,hm,hg.1,hg.2,hy.depth,hy.foot,he.mono fun _ h => h.2.2.2,
    he.mono fun _ h => h.2.2.1,h₁,h₂,?_⟩
  rw [hu.2.2.1,hu.2.2.2]
  exact h₃ ((show 0 ≤ depthM y from dist_nonneg).trans_eq hu.2.2.2)

end WallTube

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

local instance comparisonTwoU8 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem Patch.enlarge {y : M} {B B' k : ℝ} {b : WallTube p}
    (hp : b.Patch B k y) (he : B ≤ B') : b.Patch B' k y := by
  refine { hp with lower := ?_ }
  intro v
  have hn : 0 ≤ b.g (φ y) v v := by
    by_cases h : v = 0
    · rw [h,map_zero]
    · exact (hp.metric.pos.pos _ h).le
  exact (mul_le_mul_of_nonneg_right (neg_le_neg he) hn).trans (hp.lower v)
end WallTube

open WallTube

variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem patch_radius (hc : (height4.boundaryForm M).lower 1) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ B > 0, ∃ δ > 0, ∀ q ∈ (I4).boundary M, ∃ p : (I4).boundary M, ∃ b : WallTube p,
      ∀ y ∈ ball q δ, b.Patch B k y := by
  have ht : IsCompact ((I4).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (open_inside I4 M).isClosed_compl.isCompact
  let P := fun (B : ℝ) (q : M) => ∃ p : (I4).boundary M, ∃ b : WallTube p,
    ∀ᶠ y in 𝓝 q, b.Patch B k y
  have hs : ∀ᶠ B in atTop, ∀ q ∈ (I4).boundary M, P B q := by
    have help : {z : ℝ × M | P z.1 z.2} ∈ (atTop : Filter ℝ) ×ˢ (𝓝ˢ ((I4).boundary M)) := by
      apply ht.mem_prod_nhdsSet_of_forall
      intro q hq
      let p : (I4).boundary M := ⟨q,hq⟩
      obtain ⟨b⟩ := wall_tube hc p
      obtain ⟨B,_,hb⟩ := b.patches hc hk
      filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop B)
        (eventually_eventually_nhds.mpr hb)] with z hz
      exact ⟨p,b,hz.2.mono fun _ h => h.enlarge hz.1⟩
    have hu : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ (𝓝ˢ ((I4).boundary M)), P z.1 z.2 := help
    exact hu.curry.mono fun _ h => h.self_of_nhdsSet
  obtain ⟨B,hB,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and hs).exists
  let Q := fun (a : Σ p : (I4).boundary M, WallTube p) (y : M) => a.2.Patch B k y
  have hu (q : (I4).boundary M) : ∃ a, ∀ᶠ y in 𝓝 (q:M), Q a y := by
    obtain ⟨p,b,h⟩ := ha q q.property
    exact ⟨⟨p,b⟩,h⟩
  obtain ⟨δ,hδ,hh⟩ := uniform_collar hu
  refine ⟨B,hB,δ,hδ,?_⟩
  intro q hq
  obtain ⟨⟨p,b⟩,he⟩ := hh q hq
  exact ⟨p,b,he⟩

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem rate_formula {S : Set ℝ} {z V : ℝ → E} {ρ : E → ℝ}
    (hs : ContDiffAt ℝ 2 ρ (z t))
    (hz : HasDerivWithinAt z (V t) S t)
    (hv : HasDerivWithinAt V (-gamma g (z t) (V t) (V t)) S t) :
    HasDerivWithinAt (ρ ∘ z) (fderiv ℝ ρ (z t) (V t)) S t ∧
    HasDerivWithinAt (fun s => fderiv ℝ ρ (z s) (V s))
      (hessian g ρ (z t) (V t) (V t)) S t := by
  have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hh := ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivWithinAt t hz
  refine ⟨hd,?_⟩
  simpa only [Function.comp_apply,map_neg,sub_eq_add_neg,hessian,add_comm] using hh.clm_apply hv

end Fermi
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
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU10 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

variable [IsRiemannianManifold I4 M] {B k : ℝ}
local notation "I₀" => Icc (0:ℝ) L
local notation "V₀" => alongChart I4 γ (p:M) (curveVelocity I4 γ (Icc 0 L))

theorem coordinates (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (ht : t ∈ I₀) (hp : γ t ∈ (φ).source) :
    HasDerivWithinAt (φ ∘ γ) (V₀ t) I₀ t ∧ b.g (φ (γ t)) (V₀ t) (V₀ t) = 1 := by
  have hd := (segment_model hc hl hu hi ht).derivative ht
  have hs := uniqueDiffOn_Icc hl t ht
  have h₁ : V₀ t = derivWithin (φ ∘ γ) I₀ t :=
    velocity_components hp (hu.cont t ht) hs hd
  have h₂ := curve_change (mem_extChartAt_source (γ t)) hp (hu.cont t ht) hd.hasDerivWithinAt
  refine ⟨by rw [h₁]; exact h₂.differentiableWithinAt.hasDerivWithinAt,?_⟩
  rw [b.ext (show φ (γ t) ∈ range I4 from mem_range_self _),← along_inner hp,
    real_inner_self_eq_norm_sq,(segment_velocity hc hl hu hi).2.1 t ht,one_pow]

theorem coords_rate (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (ht : t ∈ I₀) (hp : b.Patch B k (γ t)) :
    HasDerivWithinAt (depthM ∘ γ) (fderiv ℝ b.d.depth (φ (γ t)) (V₀ t)) I₀ t ∧
    HasDerivWithinAt (fun s => fderiv ℝ b.d.depth (φ (γ s)) (V₀ s))
      (hessian b.g b.d.depth (φ (γ t)) (V₀ t) (V₀ t)) I₀ t := by
  have hd := (b.coordinates hc hl hu hi ht hp.src).1
  have he := (segment_velocity hc hl hu hi).1 t ht _ hp.src
  rw [hd.derivWithin (uniqueDiffOn_Icc hl t ht),
    gamma_extension b.ext (I4).uniqueDiffOn (show φ (γ t) ∈ range I4 from mem_range_self _) hp.metric] at he
  obtain ⟨ha,hb⟩ := rate_formula hp.smooth hd he
  exact ⟨ha.congr_of_eventuallyEq ((hu.cont t ht).eventually hp.depth) hp.depth.eq_of_nhds,hb⟩

end WallTube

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

local instance comparisonTwoU11 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

def depthRate (γ : ℝ → M) (L : ℝ) := derivWithin (depthM ∘ γ) (Icc 0 L)

structure DepthAt (F : ℝ → ℝ) (L B k t : ℝ) : Prop where
  nonneg : 0 ≤ F t
  smooth : DifferentiableWithinAt ℝ F (Icc 0 L) t
  speed : (derivWithin F (Icc 0 L) t)^2 ≤ 1
  twice : DifferentiableWithinAt ℝ (derivWithin F (Icc 0 L)) (Icc 0 L) t
  lower : -B ≤ derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) t
  upper : derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) t ≤
    -k * (1 - (derivWithin F (Icc 0 L) t)^2)

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

variable [IsRiemannianManifold I4 M] {B k : ℝ}
local notation "I₀" => Icc (0:ℝ) L
local notation "V₀" => alongChart I4 γ (p:M) (curveVelocity I4 γ (Icc 0 L))

theorem depth_at (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (ht : t ∈ I₀) (hp : ∀ᶠ y in 𝓝 (γ t), b.Patch B k y) :
    DepthAt (depthM ∘ γ) L B k t := by
  have hp₀ := hp.self_of_nhds
  have hs := uniqueDiffOn_Icc hl t ht
  have hd := b.coords_rate hc hl hu hi ht hp₀
  have he : derivWithin (depthM ∘ γ) I₀ =ᶠ[𝓝[I₀] t]
      (fun s => fderiv ℝ b.d.depth (φ (γ s)) (V₀ s)) := by
    filter_upwards [self_mem_nhdsWithin,(hu.cont t ht).eventually hp] with s hs' hh
    exact (b.coords_rate hc hl hu hi hs' hh).1.derivWithin (uniqueDiffOn_Icc hl s hs')
  have h₁ := hd.1.derivWithin hs
  have h₂ := hd.2.congr_of_eventuallyEq he h₁
  have hv := (b.coordinates hc hl hu hi ht hp₀.src).2
  refine ⟨dist_nonneg,hd.1.differentiableWithinAt,?_,h₂.differentiableWithinAt,?_,?_⟩
  · rw [h₁,hp₀.grad]
    exact (perpendicular hp₀.metric.pos hp₀.unit (V₀ t)).2.2.trans_eq hv
  · rw [h₂.derivWithin hs]
    simpa only [hv,mul_one] using hp₀.lower (V₀ t)
  · rw [h₂.derivWithin hs,h₁]
    simpa only [hv] using hp₀.upper (V₀ t)
end WallTube

variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem depth_uniform (hc : (height4.boundaryForm M).lower 1) :
    ∃ B > 0, ∀ k ∈ Ioo (0:ℝ) 1, ∃ δ > 0, ∀ {γ : ℝ → M} {L : ℝ},
      0 < L → UnitSegment γ L → MapsTo γ (Ioo 0 L) ((I4).interior M) →
      γ 0 ∈ (I4).boundary M → ∀ t ∈ Icc 0 L, t < δ → DepthAt (depthM ∘ γ) L B k t := by
  obtain ⟨B,hB,r,hr,h₀⟩ := patch_radius hc (k:=1/2) (by constructor <;> norm_num)
  refine ⟨B,hB,?_⟩
  intro k hk
  obtain ⟨A,_,s,hs,h₁⟩ := patch_radius hc hk
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro γ L hl hu hi hw t ht ht'
  obtain ⟨p,b,hp⟩ := h₀ _ hw
  obtain ⟨q,a,hq⟩ := h₁ _ hw
  have hd : dist (γ t) (γ 0) = t := by
    rw [hu t ht _ (left_mem_Icc.mpr hl.le),sub_zero,abs_of_nonneg ht.1]
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp ht'
  have ha := a.depth_at hc hl hu hi ht ((isOpen_ball.eventually_mem
    (mem_ball.mpr (hd.trans_lt h₃))).mono (fun y h => hq y h))
  have hb := b.depth_at hc hl hu hi ht ((isOpen_ball.eventually_mem
    (mem_ball.mpr (hd.trans_lt h₂))).mono (fun y h => hp y h))
  exact ⟨ha.nonneg,ha.smooth,ha.speed,ha.twice,hb.lower,ha.upper⟩

end BoundaryArea.Four
end
