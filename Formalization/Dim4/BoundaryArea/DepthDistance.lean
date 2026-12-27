import BoundaryArea.FermiExpansion

/-! 边界形算子与坐标 Hessian 一致。沿最短路比较深度与路长并处理等号。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem segment_compare {L : ℝ} {F : ℝ → ℝ} {P : ℝ → E} (hl : 0 < L) (h₀ : F 0 = 0)
    (hf : ContinuousOn F (Icc 0 L)) (hp : ContinuousOn P (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, ∃ a, HasDerivAt F a t ∧ a ≤ 1 ∧ (a = 1 → HasDerivAt P 0 t)) :
    F L ≤ L ∧ (F L = L → P L = P 0) := by
  let J := fun t => F t - t
  have hj (t) (ht : t ∈ Ioo 0 L) : DifferentiableAt ℝ J t ∧ deriv J t ≤ 0 := by
    obtain ⟨a,ha,hb,_⟩ := hd t ht
    have hh : HasDerivAt J (a-1) t := ha.sub (hasDerivAt_id' t)
    exact ⟨hh.differentiableAt,hh.deriv.trans_le (sub_nonpos.mpr hb)⟩
  have hm : AntitoneOn J (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.sub continuousOn_id)
    · rw [interior_Icc];exact fun t ht => (hj t ht).1.differentiableWithinAt
    · rw [interior_Icc];exact fun t ht => (hj t ht).2
  have ha := left_mem_Icc.mpr hl.le
  have hb := right_mem_Icc.mpr hl.le
  have h₁ := hm ha hb hl.le
  refine ⟨by simpa [J,h₀] using h₁,?_⟩
  intro he
  have hh : EqOn F id (Icc 0 L) := by
    intro t ht
    have hl' := hm ha ht ht.1
    have hr' := hm ht hb ht.2
    unfold J at hl' hr'
    change F t = t
    linarith
  have hd' (t) (ht : t ∈ Ioo 0 L) : HasDerivAt P 0 t := by
    obtain ⟨a,ha,_,hv⟩ := hd t ht
    exact hv (ha.unique ((hasDerivAt_id t).congr_of_eventuallyEq
      (hh.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))))
  have hu (t) (ht : t ∈ Icc 0 L) : P t = P (L/2) := by
    have hm' : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne];exact ht
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hm'
    refine tendsto_nhds_unique_of_eventuallyEq ((hp t ht).mono Ioo_subset_Icc_self)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd' u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd' u hu).deriv) hs ⟨half_pos hl,half_lt_self hl⟩
  exact (hu L hb).trans (hu 0 ha).symm

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem unit_compare : ∀ᶠ y in 𝓝 x, ∀ v, g y v v = 1 →
    fderiv ℝ d.depth y v ≤ 1 ∧
    (fderiv ℝ d.depth y v = 1 → fderiv ℝ d.foot y v = 0) := by
  filter_upwards [d.gradient,d.foot_kill,d.metric.eventually] with y hn hh hg
  intro v hv
  obtain ⟨_,he,hq⟩ := perpendicular hg.pos hn.2 v
  rw [hv] at he hq
  rw [hn.1]
  refine ⟨by nlinarith,?_⟩
  intro ha
  rw [ha,one_smul,one_pow,sub_self] at he
  by_cases h : v = d.normalField y
  · rwa [h]
  · exact ((hg.pos.pos _ (sub_ne_zero.mpr h)).ne' he).elim
end Tube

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

local instance comparisonTwoU1 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

variable {p : (I4).boundary M} {g : Space 4 → Form (Space 4)}
local notation "x₀" => extChartAt I4 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem span_raw (he : EqOn g (metricIn I4 (p:M)) (range I4)) :
    spanNorm g height4.h x₀ = ‖height4.raw (p:M)‖ := by
  have hm := he (show x₀ ∈ range I4 from mem_range_self _)
  have hu : up g height4.h x₀ = -coframe I4 (p:M) (height4.raw (p:M)) := by
    unfold up
    rw [hm,Height.raw,ContinuousLinearEquiv.apply_symm_apply,map_neg,neg_neg]
  have hs := height4.raw_inner (p:M) (height4.raw (p:M))
  rw [real_inner_self_eq_norm_sq] at hs
  rw [spanNorm,hu,map_neg,← hs,Real.sqrt_sq (norm_nonneg _)]

theorem convex_wall4 (hc : (height4.boundaryForm M).lower 1)
    (he : EqOn g (metricIn I4 (p:M)) (range I4)) (hg : MetricAt g x₀) :
    ConvexWall g height4.h x₀ := by
  intro v hv
  let w := (coframe I4 (p:M)).symm v
  have heq : coframe I4 (p:M) w = v := (coframe I4 (p:M)).apply_symm_apply v
  let u : PlaneAt p (height4.normal (p:M)) :=
    ⟨w,(height4.tangent_iff p w).mpr (by rw [heq,hv])⟩
  have hh : 1 * ‖u‖ ^ 2 ≤ height4.shape p u u := hc p u
  rw [one_mul,Height.shape_eq,gamma_extension (x:=x₀) he (I4).uniqueDiffOn
    (mem_range_self _) hg] at hh
  have hu : coframe I4 (p:M) u = v := heq
  rw [hu] at hh
  have h₁ : g x₀ v v = ‖u‖^2 := by
    rw [he (show x₀ ∈ range I4 from mem_range_self _),← hu,metric_center,real_inner_self_eq_norm_sq]
    rfl
  rw [span_raw he,h₁]
  exact hh

structure WallTube (p : (I4).boundary M) where
  g : Space 4 → Form (Space 4)
  ext : EqOn g (metricIn I4 (p:M)) (range I4)
  d : Tube g height4.h (extChartAt I4 (p:M) (p:M))
  curv : ConvexWall g height4.h (extChartAt I4 (p:M) (p:M))

theorem wall_tube (hc : (height4.boundaryForm M).lower 1) (p : (I4).boundary M) :
    Nonempty (WallTube p) := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I4 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := tube hg hd' height4.nonzero (height4.zero_height p)
  exact ⟨⟨G,he,d,convex_wall4 hc he hg⟩⟩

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

local instance comparisonTwoU2 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

def r (y : M) := b.d.depth (φ y)
def z (y : M) := b.d.foot (φ y)
def base (y : M) := (φ).symm (b.z y)

structure Good (y : M) : Prop where
  src : y ∈ (φ).source
  depth : ContDiffAt ℝ 2 b.d.depth (φ y)
  foot : ContDiffAt ℝ 2 b.d.foot (φ y)
  wall : y ∈ (I4).boundary M → b.r y = 0 ∧ b.z y = φ y
  compare : ∀ v, b.g (φ y) v v = 1 → fderiv ℝ b.d.depth (φ y) v ≤ 1 ∧
    (fderiv ℝ b.d.depth (φ y) v = 1 → fderiv ℝ b.d.foot (φ y) v = 0)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem good : ∀ᶠ y in 𝓝 (p:M), b.Good y := by
  have ht : ContinuousAt φ (p:M) := continuousAt_extChartAt (I:=I4) (p:M)
  filter_upwards [extChartAt_source_mem_nhds (I:=I4) (p:M),
    ht.eventually (b.d.depth_smooth.eventually (by simp)),
    ht.eventually (b.d.foot_smooth.eventually (by simp)),
    ht.eventually b.d.on_wall,ht.eventually b.d.unit_compare] with y hy hd hf hw hu
  refine ⟨hy,hd,hf,?_,hu⟩
  intro he
  have hh : height4.h (φ y) = 0 := (wall_chart hy).mp he
  exact ⟨congrArg Prod.snd (hw hh).1,congrArg Prod.fst (hw hh).1⟩

variable [IsRiemannianManifold I4 M]

theorem shortest (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (hw : γ 0 ∈ (I4).boundary M) (hm : ∀ t ∈ Icc 0 L, b.Good (γ t)) :
    b.r (γ L) ≤ L ∧ (b.r (γ L) = L → b.z (γ L) = φ (γ 0)) := by
  have hs := (hm 0 (left_mem_Icc.mpr hl.le)).wall hw
  have ht : ContinuousOn (φ ∘ γ) (Icc 0 L) :=
    (continuousOn_extChartAt (I:=I4) (p:M)).comp hu.cont (fun t h => (hm t h).src)
  rw [← hs.2]
  apply segment_compare (F:=b.r ∘ γ) (P:=b.z ∘ γ) hl hs.1
  · exact fun t h => (hm t h).depth.continuousAt.tendsto.comp (ht t h)
  · exact fun t h => (hm t h).foot.continuousAt.tendsto.comp (ht t h)
  intro t h
  have hn := hm t (Ioo_subset_Icc_self h)
  have ha := segment_geodesic hu h hi
  have hv := chart_velocity ha.2.1 hn.src
  dsimp only at hv
  rw [ha.2.2.1] at hv
  have he : b.g (φ (γ t)) (deriv (φ ∘ γ) t) (deriv (φ ∘ γ) t) = 1 := by
    rw [b.ext (show φ (γ t) ∈ range I4 from mem_range_self _)]
    exact hv
  have hd : DifferentiableAt ℝ (φ ∘ γ) t := by
    have hh := (mdifferentiableAt_extChartAt (I:=I4) (x:=(p:M))
      (show γ t ∈ (chartAt _ (p:M)).source by rw [← extChartAt_source I4];exact hn.src)).comp t ha.2.1
    exact mdifferentiableAt_iff_differentiableAt.mp hh
  obtain ⟨h₁,h₂⟩ := hn.compare _ he
  have hdep := (hn.depth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine ⟨_,hdep,h₁,?_⟩
  intro he'
  have hf := (hn.foot.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [h₂ he'] at hf
  exact hf

end WallTube

end BoundaryArea.Four
end
