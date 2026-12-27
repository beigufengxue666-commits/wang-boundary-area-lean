import Seven.Geodesics


/-! ## MetricExtension -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 原度量在半空间外的局部有限阶延拓。联络与曲率在边界处也一致。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Seven

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {G g : E → Form E} {S : Set E}

theorem gamma_extension (he : EqOn G g S) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : MetricAt G x) :
    gammaOn g S x = gamma G x := by
  have hh := (hd.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    (s:=S)
  have hk := (hh.congr' he.symm hx).fderivWithin (hu _ hx)
  rw [gammaOn,← he hx,hk,gamma]

theorem curvature_extension [FiniteDimensional ℝ E]
    (he : EqOn G g S) (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (hd : MetricAt G x) :
    curvatureOn g S x = curvatureForm (gamma G x) (fderiv ℝ (gamma G) x) := by
  have hh := (hd.regular.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt (s:=S)
  have hk : gammaOn g S =ᶠ[𝓝[S] x] gamma G := by
    filter_upwards [self_mem_nhdsWithin,hd.eventually.filter_mono nhdsWithin_le_nhds]
      with y hy hm
    exact gamma_extension he hu hy hm
  rw [curvatureOn,gamma_extension he hu hx hd,hk.fderivWithin_eq_of_mem (𝕜:=ℝ) hx,
    hh.fderivWithin (hu _ hx)]

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M]
    [IsManifold (𝓡∂ 7) 1 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 7) y)]

theorem chart_extension {k : ℕ} (hk : 2 ≤ k)
    [IsContMDiffRiemannianBundle (𝓡∂ 7) k (Space 7) (fun y : M => TangentSpace (𝓡∂ 7) y)]
    (p : (𝓡∂ 7).boundary M) :
    let x := extChartAt (𝓡∂ 7) (p:M) (p:M)
    ∃ G : Space 7 → Form (Space 7),
      EqOn G (metricIn (𝓡∂ 7) (p:M)) (range (𝓡∂ 7)) ∧
      ContDiffAt ℝ k G x ∧ MetricAt G x := by
  let b := EuclideanSpace.single (0:Fin 7) (1:ℝ)
  have hb : height7.h b = 1 := by
    change EuclideanSpace.single (0:Fin 7) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  exact Wall.metric_extension hk (𝓡∂ 7).uniqueDiffOn (h:=height7.h) height7.model hb
    (height7.zero_height p) (metricIn_order (𝓡∂ 7) (k:=k) (p:M)) (positive_in (𝓡∂ 7) (p:M))

end BoundaryArea.LC
end
end

/-! ## WallBent -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 原稿的第二基本形式条件给出边界图中严格的切向凸性。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 2 (Space 7) (fun y : M => TangentSpace I7 y)]


theorem height_bent (hc : (height7.boundaryForm M).lower 1) (p : (I7).boundary M)
    {g : Space 7 → Form (Space 7)}
    (he : EqOn g (metricIn I7 (p:M)) (range I7))
    (hg : MetricAt g (extChartAt I7 (p:M) (p:M))) :
    Bent g height7.h (extChartAt I7 (p:M) (p:M)) := by
  intro v hv ht
  let w := (coframe I7 (p:M)).symm v
  have heq : coframe I7 (p:M) w = v := (coframe I7 (p:M)).apply_symm_apply v
  let u : PlaneAt p (height7.normal (p:M)) :=
    ⟨w,(height7.tangent_iff p w).mpr (by rw [heq,ht])⟩
  have hu : u ≠ 0 := by
    intro h₀
    have hz : w = 0 := congrArg Subtype.val h₀
    apply hv
    rw [← heq,hz,map_zero]
  have hpos : 0 < height7.shape p u u :=
    lt_of_lt_of_le (mul_pos zero_lt_one (pow_pos (norm_pos_iff.mpr hu) 2)) (hc p u)
  rw [Height.shape_eq,gamma_extension (x:=extChartAt I7 (p:M) (p:M)) he (I7).uniqueDiffOn (mem_range_self _) hg] at hpos
  have hu' : coframe I7 (p:M) u = v := heq
  rw [hu'] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

end BoundaryArea.Seven

namespace BoundaryArea.Intrinsic

/-- ShortCharts 所需的严格三角性质也足以反推该接口。若折线路径严格更长，
    可直接用内蕴距离作 δ。此时接口中针对取等的蕴涵前提不成立。 -/
theorem short_iff_strict {X : Type*} [MetricSpace X] {O : Set X} :
    ShortCharts O ↔ ∀ p ∉ O, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      a ≠ b → a ≠ p → b ≠ p → dist a b < dist a p + dist p b := by
  refine ⟨fun h _ hp => h.strict hp,?_⟩
  intro h p hp
  obtain ⟨U,hU,hs⟩ := h p hp
  refine ⟨U,hU,dist,fun _ _ _ _ => le_rfl,?_⟩
  intro a ha b hb hab
  have hc : Barrier (fun _ => 1) :=
    ⟨continuousOn_const,zero_le_one,zero_le_one,fun _ _ h₀ => (not_le.mpr zero_lt_one h₀).elim⟩
  exact ⟨_,hc,fun _ => le_rfl,fun hp' hp'' he => ((hs a ha b hb hab hp' hp'').not_ge he).elim⟩

end BoundaryArea.Intrinsic
end
end

/-! ## CutCorner -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 接触点正规坐标中的割角论证。只用以该点为中心的一张正规图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}


namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

include d in
theorem strict_corner {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, a ≠ p → b ≠ p → dist a b < dist a p + dist p b := by
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp (d.minimizing he hr hx hb)
  refine ⟨U,hU,?_⟩
  intro a ha b hb' hap hbp
  let φ := extChartAt I p
  let x := φ p
  let v := d.e.symm (φ a)
  let w := d.e.symm (φ b)
  obtain ⟨hv,hv',hm,he₁,ht⟩ := hu a ha hap
  obtain ⟨hw,hw',hn,he₂,hs⟩ := hu b hb' hbp
  have ha₀ : 0 < dist p a := dist_pos.mpr hap.symm
  have hb₀ : 0 < dist p b := dist_pos.mpr hbp.symm
  have ha' : g x v v = (dist p a)^2 := by
    rw [he₁,Real.sq_sqrt (d.metric.pos.nonneg _)]
  have hb'' : g x w w = (dist p b)^2 := by
    rw [he₂,Real.sq_sqrt (d.metric.pos.nonneg _)]
  have hgap := inward_gap d.metric.pos hv' hw' ha₀ hb₀ ha' hb''
  let D := g x (w-v) (w-v)
  have hD : 0 ≤ D := d.metric.pos.nonneg _
  have hlt : Real.sqrt D < dist p a + dist p b :=
    (Real.sqrt_lt (hD) (add_pos ha₀ hb₀).le).mpr hgap
  obtain ⟨R,hR,hR'⟩ := exists_between hlt
  have hp := (Real.sqrt_nonneg _).trans_lt hR
  have h₁ : D < R^2 := (Real.sqrt_lt hD hp.le).mp hR
  have hA : HasDerivAt (radial d.e v) v 0 := by
    have hd := (hv 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
    exact hd.congr_deriv (d.begins v).2
  have hB : HasDerivAt (radial d.e w) w 0 := by
    have hd := (hw 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
    exact hd.congr_deriv (d.begins w).2
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
    exact ⟨extChartAt_target_subset_range (I:=I) p (hm (Ioc_subset_Icc_self h)),
      extChartAt_target_subset_range (I:=I) p (hn (Ioc_subset_Icc_self h))⟩
  have H' := chord_bound he d.metric.smooth.continuousAt hA hB
    (d.begins v).1 (d.begins w).1 H hp h₁
  obtain ⟨t,ht',hc⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and H').exists
  have h₀ := Ioc_subset_Icc_self ht'
  have hd := dist_triangle a (φ.symm (radial d.e v t)) b
  have hd' := dist_triangle (φ.symm (radial d.e v t)) (φ.symm (radial d.e w t)) b
  have he' := ht t h₀
  rw [dist_comm _ a] at he'
  rw [dist_comm a p]
  linarith only [hd,hd',he',hs t h₀,hc,mul_lt_mul_of_pos_left hR' ht'.1]

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## NoExtension -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从半空间的度量及第二基本形式下界直接得到短线的内部性。
七维刚性入口不再要求外部距离延拓。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance bundleTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem wall_short (hc : (height7.boundaryForm M).lower 1) :
    ShortCharts ((I7).interior M) := by
  apply short_iff_strict.mpr
  intro q hq
  have hh : q ∈ (I7).boundary M := by rwa [← ModelWithCorners.compl_interior]
  let p : (I7).boundary M := ⟨q,hh⟩
  haveI : IsContMDiffRiemannianBundle I7 (↑(3:ℕ)) (Space 7)
      (fun y : M => TangentSpace I7 y) := by norm_num; infer_instance
  obtain ⟨g,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hb := height_bent hc p he hg
  obtain ⟨d⟩ := normal_disk hg (by simpa using hd)
  obtain ⟨U,hU,hu⟩ := d.strict_corner he height7.model (height7.zero_height p) hb
  exact ⟨U,hU,fun a ha b hb' _ => hu a ha b hb'⟩

variable [CompactSpace M]

theorem metric_segments (hc : (height7.boundaryForm M).lower 1) :
    Segments ((I7).interior M) :=
  inside_segments I7 (wall_short hc)

end BoundaryArea.Seven
end
end

/-! ## StartRay -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 任意从边界出发的非退化最短路都有严格内向的单位初速度。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))


theorem start_ray {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hd : ContDiffAt ℝ 3 g (extChartAt I p p))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) : ∃ r : ℝ, 0 < r ∧ ∀ L ∈ Ioc 0 r, ∀ γ : ℝ → M, UnitSegment γ L → γ 0 = p →
    ∃ w, g (extChartAt I p p) w w = 1 ∧ 0 < h w ∧
      ∀ t ∈ Icc 0 L, γ t ∈ (extChartAt I p).source ∧
        extChartAt I p (γ t) = d.e (t • w) := by
  let φ := extChartAt I p
  have hg := d.minimizing he hr hx hb
  have hdist : ∀ᶠ q in 𝓝 p, let v := d.e.symm (φ q);
      dist p q = Real.sqrt (g (φ p) v v) := by
    filter_upwards [hg] with q hq
    dsimp only
    by_cases ht : q = p
    · subst q
      unfold φ
      rw [d.center,map_zero,Real.sqrt_zero,dist_self]
    exact (hq ht).2.2.2.1
  obtain ⟨R,hR,hseg⟩ := d.log_segment he hd hdist
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp hg
  refine ⟨min R (δ/2),lt_min hR (half_pos hδ),?_⟩
  intro s hs γ hc h₀
  have h₂ : s ≤ R := hs.2.trans (min_le_left _ _)
  obtain ⟨w,hw,ha⟩ := hseg s ⟨hs.1,h₂⟩ γ h₀ hc
  have ht : dist (γ s) p = s := by
    rw [← h₀,hc s ⟨hs.1.le,le_rfl⟩ 0 ⟨le_rfl,hs.1.le⟩,sub_zero,abs_of_pos hs.1]
  have hy : γ s ∈ ball p δ := by
    rw [mem_ball,ht]
    exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hδ)
  have hv := (hh _ hy (dist_pos.mp (hs.1.trans_eq ht.symm))).2.1
  rw [(ha s ⟨hs.1.le,le_rfl⟩).2.2,map_smul,smul_eq_mul] at hv
  exact ⟨w,hw,pos_of_mul_pos_right hv hs.1.le,fun t h => ⟨(ha t h).1,(ha t h).2.1⟩⟩

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## RaysNear -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 统一选择速度球，使端点在半空间内的全部射线最短。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem rays_near {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∀ᶠ v in 𝓝 (0:E), d.e v ∈ range I →
      GoodRay g d.e v ∧ MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target ∧
      (v ≠ 0 → 0 < h v) ∧
      dist p ((extChartAt I p).symm (d.e v)) = Real.sqrt (g (extChartAt I p p) v v) := by
  let φ := extChartAt I p
  have ht : ∀ᶠ y in 𝓝 (φ p), y ∈ range I → y ∈ φ.target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hl : Tendsto d.e (𝓝 0) (𝓝 (φ p)) := by
    simpa only [d.germ.origin] using d.smooth.continuousAt.tendsto
  have hu : Tendsto φ.symm (𝓝[range I] (φ p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range' (I:=I) (mem_extChartAt_source p)).le
  have hg : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [hg,d.in_neighborhood ht,d.stay hb hx,d.e.open_source.mem_nhds d.source,
    hl.eventually (eventually_nhdsWithin_iff.mp (hu.eventually (d.distance_eq he)))]
    with v hv ha hs hi hd
  intro hy
  have h₀ : 0 ≤ h (d.e v) := by rwa [hr] at hy
  have hm : MapsTo (radial d.e v) (Icc 0 1) φ.target := by
    intro t h₁
    apply ha t h₁
    rw [hr]
    by_cases hn : v = 0
    · change 0 ≤ h (d.e (t • v))
      rw [hn,smul_zero,d.germ.origin,hx]
    · exact (hs hn h₀).1 t h₁
  have hz : d.e v ∈ φ.target := by
    simpa only [radial,one_smul] using hm (right_mem_Icc.mpr zero_le_one)
  have hi' : d.e.symm (φ (φ.symm (d.e v))) = v := by rw [φ.right_inv hz,d.e.left_inv hi]
  exact ⟨hv,hm,fun hn => (hs hn h₀).2,(hd hy v hi' hv hm).1⟩

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskBall -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 一个闭速度球上的共同控制。定义域只由半径和端点的半空间约束给出。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} (d : NormalDisk g (extChartAt I (p:M) (p:M))) (L : E ≃L[ℝ] E)

def domain (r : ℝ) := closedBall (0:E) r ∩ d.map L ⁻¹' range I

structure Radius (h : E →L[ℝ] ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ∀ z ∈ closedBall (0:E) r, ContDiffAt ℝ 2 (d.map L) z
  metric_cont : ∀ a b, ContinuousOn (fun y => pulledMetric g (d.map L) y a b) (closedBall 0 r)
  ray : ∀ z ∈ d.domain L r, GoodRay g d.e (L z)
  target : ∀ z ∈ d.domain L r, MapsTo (radial d.e (L z)) (Icc 0 1) (extChartAt I (p:M)).target
  inward : ∀ z ∈ d.domain L r, z ≠ 0 → 0 < h (L z)
  distance : ∀ z ∈ d.domain L r,
    dist (p:M) ((extChartAt I (p:M)).symm (d.map L z)) = ‖z‖
  inverse : ∀ z ∈ closedBall (0:E) r, d.e.symm (d.map L z) = L z

theorem radius (he : EqOn g (metricIn I (p:M)) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I (p:M) (p:M)) = 0)
    (hb : Bent g h (extChartAt I (p:M) (p:M)))
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    ∃ r, d.Radius L h r := by
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  have hv := hl.eventually (d.rays_near he hr hx hb)
  have hi := hl.eventually (eventually_mem_set.mpr (d.e.open_source.mem_nhds d.source))
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff_ball.mp ((d.regular L).and (hv.and hi))
  have hn := closedBall_subset_ball (x:=(0:E)) (half_lt_self hr')
  refine ⟨r/2,half_pos hr',fun z hz => (hh z (hn hz)).1.1,
    fun a b z hz => ((hh z (hn hz)).1.2 a b).continuousWithinAt,?_,?_,?_,?_,?_⟩
  · exact fun z hz => ((hh z (hn hz.1)).2.1 hz.2).1
  · exact fun z hz => ((hh z (hn hz.1)).2.1 hz.2).2.1
  · exact fun z hz he' => ((hh z (hn hz.1)).2.1 hz.2).2.2.1 (by
      intro he₀; exact he' (L.injective (he₀.trans (map_zero L).symm)))
  · intro z hz
    have ht := ((hh z (hn hz.1)).2.1 hz.2).2.2.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at ht
    exact ht
  · exact fun z hz => d.e.left_inv (hh z (hn hz)).2.2

end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskFlow -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 端点定义域闭且星形，其上每条径向线的距离等于初速乘以时间差。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)
include a


omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
theorem at_end {z : E} (hz : z ∈ d.domain L r) : d.map L z ∈ (extChartAt I (p:M)).target := by
  have hm := a.target z hz (right_mem_Icc.mpr zero_le_one)
  rwa [radial,one_smul] at hm

omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
theorem star {z : E} (hz : z ∈ d.domain L r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • z ∈ d.domain L r := by
  refine ⟨?_,?_⟩
  · have h₀ : ‖z‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h₀
  · change d.e (L (t • z)) ∈ range I
    rw [map_smul]
    exact extChartAt_target_subset_range (I:=I) (p:M) (a.target z hz ht)

theorem rate (he : EqOn g (metricIn I (p:M)) (range I))
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    {z : E} (hz : z ∈ d.domain L r) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    dist ((extChartAt I (p:M)).symm (d.map L (u • z)))
      ((extChartAt I (p:M)).symm (d.map L (v • z))) ≤ |u-v| * ‖z‖ := by
  have hh (t : ℝ) : d.map L (t • z) = radial d.e (L z) t := by
    change d.e (L (t • z)) = _
    rw [map_smul]; rfl
  rw [hh,hh]
  have hr {s t : ℝ} (h₁ : 0 ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ 1) :=
    d.subcost he (a.ray z hz) (a.target z hz) h₁ h₂ h₃
  rcases le_total u v with hl | hl
  · have h₁ := hr hu.1 hl hv.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at h₁
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  · have h₁ := hr hv.1 hl hu.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at h₁
    rwa [dist_comm,abs_of_nonneg (sub_nonneg.mpr hl)]

def flow (he : EqOn g (metricIn I (p:M)) (range I)) (hr : range I = {z | 0 ≤ h z})
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    Flow E (p:M) where
  F := (extChartAt I (p:M)).symm ∘ d.map L
  T := d.domain L r
  closed := by
    have ha : ContinuousOn (d.map L) (closedBall 0 r) :=
      fun z hz => (a.smooth z hz).continuousAt.continuousWithinAt
    exact ha.preimage_isClosed_of_isClosed isClosed_closedBall
      (by rw [hr]; exact isClosed_le continuous_const h.continuous)
  origin := by
    rw [Function.comp_apply,d.zero]
    exact (extChartAt I (p:M)).left_inv (mem_extChartAt_source _)
  cont := (continuousOn_extChartAt_symm (p:M)).comp
    (fun z hz => (a.smooth z hz.1).continuousAt.continuousWithinAt) (fun _ hz => a.at_end hz)
  star := fun _ hz _ ht => a.star hz ht
  speed := fun _ hz _ hu _ hv => a.rate he hL hz hu hv

end Radius
end NormalDisk
end BoundaryArea.LC
end
end

/-! ## CenteredDifferential -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 将度量意义的等距微分转换成刚性论证所要求的、保中心距离的局部图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]


theorem centered_differential {F : E → M} {z : E} {D : E →L[ℝ] E}
    (hp : F z ∈ I.interior M)
    (hd : HasStrictFDerivAt (extChartAt I (F z) ∘ F) D z)
    (hi : ∀ v, metricIn I (F z) (extChartAt I (F z) (F z)) (D v) (D v) = inner ℝ v v) :
    ChartDifferential F z := by
  let p := F z
  let x := extChartAt I p p
  obtain ⟨d,hdist⟩ := center_disk hp
  have hin : Function.Injective D.toLinearMap := by
    intro a b h
    have h₀ : D (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hh := hi (a-b)
    rw [h₀,map_zero,real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm))
  have hsu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hin
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hin,hsu⟩).toContinuousLinearEquiv
  let φ := ((openChart I p).trans d.e.symm).trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ d.e.target := by
    have hy := d.e.map_source d.source
    rw [d.germ.origin] at hy
    exact hy
  refine ⟨φ,LinearIsometryEquiv.refl ℝ E,⟨⟨openChart_mem hp,hx⟩,mem_univ _⟩,?_,?_⟩
  · filter_upwards [hdist] with q hq
    let u := d.e.symm (extChartAt I p q)
    have hv := hi (L.symm u)
    change metricIn I p x (L (L.symm u)) (L (L.symm u)) = _ at hv
    rw [L.apply_symm_apply,real_inner_self_eq_norm_sq] at hv
    have hz : φ p = 0 := by
      change L.symm (d.e.symm (extChartAt I p p)) = 0
      rw [d.center,map_zero]
    change dist (φ q) (φ p) = dist q p
    rw [hz,dist_zero_right,dist_comm q p]
    change dist p q = Real.sqrt (metricIn I p x u u) at hq
    rw [hq,hv,Real.sqrt_sq (norm_nonneg _)]
    rfl
  · have hh : fderiv ℝ d.e.symm x = ContinuousLinearMap.id ℝ E := by
      ext v
      have ht := d.inverse_deriv.self_of_nhds v
      rw [d.center,(d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))).fderiv] at ht
      exact ht
    have hg : HasStrictFDerivAt d.e.symm (ContinuousLinearMap.id ℝ E) x := by
      rw [← hh]
      exact d.inverse.hasStrictFDerivAt (by norm_num)
    have ha : HasStrictFDerivAt (d.e.symm ∘ (extChartAt I p ∘ F)) (L : E →L[ℝ] E) z :=
      hg.comp z hd
    have he := L.symm.toContinuousLinearMap.hasStrictFDerivAt.comp z ha
    have h₁ : L.symm.toContinuousLinearMap.comp (L : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext b; exact L.symm_apply_apply b
    rw [h₁] at he
    exact he

end BoundaryArea.LC
end
end

/-! ## PullChart -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 内点处在任一坐标表示中检验等距微分，即可取得刚性定理所需的正规图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]



theorem pull_chart {B : E → E} {z : E} {g : E → Form E}
    (hy : B z ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm (B z) ∈ I.interior M)
    (hd : ContDiffAt ℝ 1 B z)
    (he : EqOn g (metricIn I p) (range I))
    (hh : ∀ a b, pulledMetric g B z a b = inner ℝ a b) :
    ChartDifferential ((extChartAt I p).symm ∘ B) z := by
  let q := (extChartAt I p).symm (B z)
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hx : extChartAt I p q = B z := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  haveI : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  have hs := chart_pulls hp hq hn
  have ht := (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  rw [hx] at hs ht hn
  have ht' : HasStrictFDerivAt T (fderiv ℝ T (B z)) (B z) :=
    ht.hasStrictFDerivAt (by norm_num)
  apply centered_differential (F:=(extChartAt I p).symm ∘ B) (z:=z) hi (ht'.comp z (hd.hasStrictFDerivAt (by norm_num)))
  intro v
  have h := hh v v
  unfold pulledMetric at h
  rw [he (interior_subset hn),hs.self_of_nhds] at h
  exact h

end BoundaryArea.LC
end
end

/-! ## DiskPolar -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 由真实指数映射取得 Polar，度量恒等的内点自动带有刚性证明需要的局部图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)



variable [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    (he : EqOn g (metricIn I (p:M)) (range I)) (hr : range I = {z | 0 ≤ h z})
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b)

def polar : Polar E p where
  toFlow := a.flow he hr hL
  G := pulledMetric g (d.map L)
  smoothMetric := fun u v => (a.metric_cont u v).mono fun _ hz => hz.1.1
  originChart := by
    refine ⟨d.map L,L,extChartAt I (p:M),d.strict L,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((extChartAt I (p:M)).right_inv (a.at_end hz.1)).symm
  radialChart := by
    intro z hz heq hi
    exact pull_chart (a.at_end hz.1) hi ((a.smooth z hz.1.1).of_le (by norm_num)) he heq

theorem shortest : (a.polar he hr hL).toFlow.D = d.domain L r := by
  refine Set.Subset.antisymm inter_subset_left (fun z hz => ⟨hz,?_⟩)
  change dist ((extChartAt I (p:M)).symm (d.map L z)) (p:M) = ‖z‖
  rw [dist_comm,a.distance z hz]

theorem injective : InjOn (a.polar he hr hL).F (a.polar he hr hL).toFlow.D := by
  rw [a.shortest he hr hL]
  intro x hx y hy heq
  have h₁ := (extChartAt I (p:M)).symm.injOn (a.at_end hx) (a.at_end hy) heq
  exact L.injective ((a.inverse x hx.1).symm.trans
    ((congrArg d.e.symm h₁).trans (a.inverse y hy.1)))

end Radius
end NormalDisk
end BoundaryArea.LC
end
end

/-! ## DiskCover -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 缩小速度球后，指数映射的像恰好是同半径的闭距离球。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)
include a


theorem shrink {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : d.Radius L h s := by
  have hi := closedBall_subset_closedBall (x:=(0:E)) hsr
  have hj : d.domain L s ⊆ d.domain L r := fun _ hz => ⟨hi hz.1,hz.2⟩
  exact ⟨hs,fun z hz => a.smooth z (hi hz),fun b c => (a.metric_cont b c).mono hi,
    fun z hz => a.ray z (hj hz),fun z hz => a.target z (hj hz),fun z hz => a.inward z (hj hz),
    fun z hz => a.distance z (hj hz),fun z hz => a.inverse z (hi hz)⟩

theorem covers :
    ∃ s, d.Radius L h s ∧
      ((extChartAt I (p:M)).symm ∘ d.map L) '' d.domain L s = closedBall (p:M) s := by
  let φ := extChartAt I (p:M)
  have hc := (continuousAt_extChartAt (I:=I) (p:M)).tendsto
  have hi : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using L.symm.continuous.tendsto 0
  have hv := hi.comp (d.inv_limit.comp hc)
  have hn : ∀ᶠ q in 𝓝 (p:M), q ∈ (φ.symm ∘ d.map L) '' d.domain L r := by
    filter_upwards [extChartAt_source_mem_nhds (I:=I) (p:M),hc.eventually d.inverse_eq,
      hv.eventually (eventually_mem_set.mpr (closedBall_mem_nhds (0:E) a.pos))] with q hq he hl
    let z := L.symm (d.e.symm (φ q))
    have heq : d.map L z = φ q := by
      change d.e (L (L.symm _)) = _
      rw [L.apply_symm_apply]
      exact he
    have hm : d.map L z ∈ range I := by rw [heq]; exact mem_range_self _
    exact ⟨z,⟨hl,hm⟩,(congrArg φ.symm heq).trans (φ.left_inv hq)⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let s := min r (δ/2)
  have hs := a.shrink (lt_min a.pos (half_pos hδ)) (min_le_left _ _)
  refine ⟨s,hs,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_comm,Function.comp_apply,hs.distance z hz]
    simpa only [mem_closedBall,dist_zero_right] using hz.1
  · intro q hq
    have ht : s < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    obtain ⟨z,hz,rfl⟩ := hu q (closedBall_subset_ball ht hq)
    rw [mem_closedBall,dist_comm,Function.comp_apply,a.distance z hz] at hq
    exact ⟨z,⟨by rwa [mem_closedBall,dist_zero_right],hz.2⟩,rfl⟩

end Radius
end NormalDisk
end BoundaryArea.LC
end
end

/-! ## BoundaryFlow -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 真实半空间图上的联合正则测地线流。初始位置与初始速度允许同时变化。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Seven
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M]
    [IsManifold (𝓡∂ 7) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 7) y)]

abbrev Phase7 := (Space 7 × Space 7) × ℝ
abbrev Flow7 := Phase7 → Space 7 × Space 7

def follows {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Space 7) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] (p : M)
    (Φ : Flow7) (z : Phase7) : Prop :=
  let φ := extChartAt I p
  let f := fun t => φ.symm (Φ (z.1,t)).1
  let V := fun t => liftAt I p (f t) (Φ (z.1,t)).2
  (Φ z).1 ∈ φ.target ∧ f z.2 ∈ I.interior M ∧ InCharts I f V z.2

theorem follows_of_extension [IsContMDiffRiemannianBundle (𝓡∂ 7) 2 (Space 7)
    (fun y : M => TangentSpace (𝓡∂ 7) y)] {p : M}
    {G : Space 7 → Form (Space 7)} {Φ : Flow7} {z : Phase7}
    (he : EqOn G (metricIn (𝓡∂ 7) p) (range (𝓡∂ 7)))
    (hp : (Φ z).1 ∈ (extChartAt (𝓡∂ 7) p).target)
    (hi : (Φ z).1 ∈ interior (range (𝓡∂ 7))) (hd : MetricAt G (Φ z).1)
    (hr : Runs G Φ z) : follows (𝓡∂ 7) p Φ z := by
  let φ := extChartAt (𝓡∂ 7) p
  have h₀ : φ.symm (Φ z).1 ∈ (𝓡∂ 7).interior M := by
    apply chart_interior (φ.map_target hp)
    rw [φ.right_inv hp]
    exact hi
  have hh := gamma_extension he (𝓡∂ 7).uniqueDiffOn (interior_subset hi) hd
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hi)] at hh
  refine ⟨hp,h₀,geodesic_in_charts hp h₀ ⟨hr.2.1,?_⟩⟩
  change HasDerivAt (fun s => (Φ (z.1,s)).2)
    (-gamma (metricIn (𝓡∂ 7) p) (Φ z).1 (Φ z).2 (Φ z).2) z.2
  rw [hh]
  exact hr.2.2

theorem boundary_flow {n : ℕ} (hn : 1 ≤ n)
    [IsContMDiffRiemannianBundle (𝓡∂ 7) (↑(n+1 : ℕ)) (Space 7)
      (fun y : M => TangentSpace (𝓡∂ 7) y)]
    (p : (𝓡∂ 7).boundary M) (w : TangentSpace (𝓡∂ 7) (p:M))
    (hw : inner ℝ (height7.normal (p:M)) w < 0) :
    let x := extChartAt (𝓡∂ 7) (p:M) (p:M)
    let v := coframe (𝓡∂ 7) (p:M) w
    ∃ (G : Space 7 → Form (Space 7)) (Φ : Flow7),
      EqOn G (metricIn (𝓡∂ 7) (p:M)) (range (𝓡∂ 7)) ∧ MetricAt G x ∧
      ContDiffAt ℝ (↑(n+1 : ℕ)) G x ∧
      ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ n Φ z ∧ Runs G Φ z ∧
        (0 ≤ height7.h z.1.1 → 0 < z.2 → follows (𝓡∂ 7) (p:M) Φ z) := by
  let x := extChartAt (𝓡∂ 7) (p:M) (p:M)
  let v := coframe (𝓡∂ 7) (p:M) w
  have hk : 2 ≤ n+1 := by omega
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 7) 2 (Space 7)
      (fun y : M => TangentSpace (𝓡∂ 7) y) :=
    IsContMDiffRiemannianBundle.of_le (n:=↑(n+1 : ℕ)) (by exact_mod_cast hk)
  obtain ⟨G,he,hg,hd⟩ := chart_extension hk p
  have hg' := hg
  rw [Nat.cast_succ] at hg'
  obtain ⟨Φ,hΦ⟩ := geodesic_flow hn hd.pos hg' v
  have hr := hΦ.mono fun _ h => h.2
  have hv : 0 < height7.h v := by
    rw [Height.normal_inner,neg_lt_zero] at hw
    exact pos_of_mul_pos_right hw (by positivity)
  have hc : ContinuousAt Φ ((x,v),0) := hΦ.self_of_nhds.1.continuousAt
  have ht : Tendsto (fun z => (Φ z).1) (𝓝 ((x,v),0)) (𝓝 x) := by
    have h₀ : Φ ((x,v),0) = (x,v) := hr.self_of_nhds.1
    simpa only [h₀] using hc.fst.tendsto
  have htar : ∀ᶠ y in 𝓝 x, y ∈ range (𝓡∂ 7) → y ∈ (extChartAt (𝓡∂ 7) (p:M)).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))
  refine ⟨G,Φ,he,hd,hg,?_⟩
  filter_upwards [hΦ,inward_uniform hv hc hr,ht.eventually htar,ht.eventually hd.eventually]
    with z hz hi hp hm
  refine ⟨hz.1,hz.2,?_⟩
  intro h₀ h₁
  have h₂ : (Φ z).1 ∈ interior (range (𝓡∂ 7)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hi h₀ h₁
  exact follows_of_extension he (hp (interior_subset h₂)) h₂ hm hz.2

end BoundaryArea.LC
end
end

/-! ## ChartFrame -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从给定单位向量出发，补全横向基，并推至边界图上的延拓度量。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Submodule
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Seven

theorem complete_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hu : ‖v‖ = 1)
    (hd : Module.finrank ℝ E = 6 + 1) :
    ∃ e : Fin 6 → E, Orthonormal ℝ (Fin.cons v e : Fin 7 → E) := by
  haveI : Fact (Module.finrank ℝ E = 6 + 1) := ⟨hd⟩
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let b : OrthonormalBasis (Fin 6) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 6 hn
  refine ⟨fun i => b i,orthonormal_iff_ite.mpr ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [real_inner_self_eq_norm_sq,hu]
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero j),if_false]
    exact mem_orthogonal_singleton_iff_inner_right.mp (b j).property
  · rename_i i
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_false]
    exact mem_orthogonal_singleton_iff_inner_left.mp (b i).property
  · rename_i i j
    simp only [Fin.cons_succ,Fin.succ_inj]
    exact orthonormal_iff_ite.mp b.orthonormal i j

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M]
    [IsManifold (𝓡∂ 7) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 7) y)]

theorem chart_frame {p : M} {w : TangentSpace (𝓡∂ 7) p} (hu : ‖w‖ = 1)
    {G : Space 7 → Form (Space 7)} (he : EqOn G (metricIn (𝓡∂ 7) p) (range (𝓡∂ 7))) :
    ∃ e : Fin 6 → Space 7, Ortho (G (extChartAt (𝓡∂ 7) p p)) (Fin.cons (coframe (𝓡∂ 7) p w) e) := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡∂ 7) p) :=
    FiniteDimensional.of_injective (coframe (𝓡∂ 7) p).toLinearEquiv.toLinearMap (coframe (𝓡∂ 7) p).injective
  obtain ⟨b,hb⟩ := complete_direction hu (Height.tangent_dim (𝓡∂ 7) p)
  let T := coframe (𝓡∂ 7) p
  have eq (i : Fin 7) : (Fin.cons (T w) (fun j => T (b j)) : Fin 7 → Space 7) i =
      T ((Fin.cons w b : Fin 7 → TangentSpace (𝓡∂ 7) p) i) := by
    cases i using Fin.cases <;> simp
  refine ⟨fun j => T (b j),?_⟩
  intro i j
  rw [he (show extChartAt (𝓡∂ 7) p p ∈ range (𝓡∂ 7) from mem_range_self _),eq,eq]
  unfold T
  rw [metric_center]
  exact orthonormal_iff_ite.mp hb i j

end BoundaryArea.LC
end
end

/-! ## PoleAxis -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 将同一个欧氏单位方向固定为各极点的内法向，并精确计算余弦。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]

theorem pole_axis {p : (I7).boundary M} {G : Space 7 → Form (Space 7)}
    (he : EqOn G (metricIn I7 (p:M)) (range I7)) (c : Dir) :
    ∃ L : Space 7 ≃L[ℝ] Space 7,
      (∀ a b, G (extChartAt I7 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) ∧
      (L c = coframe I7 (p:M) (-(height7.normal (p:M)))) ∧
      ∀ z, inner ℝ z (c:Space 7) = ‖height7.raw (p:M)‖⁻¹ * height7.h (L z) := by
  have hu : ‖-(height7.normal (p:M))‖ = 1 := by rw [norm_neg,height7.unit]
  obtain ⟨e,ho⟩ := chart_frame hu he
  have hd : Module.finrank ℝ (Space 7) = 6+1 := by simp [Space]
  obtain ⟨u,hc⟩ := complete_direction (show ‖(c:Space 7)‖ = 1 from mem_sphere_zero_iff_norm.mp c.property) hd
  obtain ⟨L,hL,hg⟩ := aligned_equiv hd hd
    (show Ortho (innerSL ℝ) (Fin.cons (c:Space 7) u) from orthonormal_iff_ite.mp hc) ho
  have ha : L c = coframe I7 (p:M) (-(height7.normal (p:M))) := by
    simpa only [Fin.cons_zero] using hL 0
  refine ⟨L,hg,ha,?_⟩
  intro z
  let v := (coframe I7 (p:M)).symm (L z)
  have hv : coframe I7 (p:M) v = L z := (coframe I7 (p:M)).apply_symm_apply _
  rw [real_inner_comm,← hg,ha,he (show extChartAt I7 (p:M) (p:M) ∈ range I7 from mem_range_self _),
    ← hv,metric_center,inner_neg_left,height7.normal_inner,neg_neg]

end BoundaryArea.Seven
end
end

/-! ## LocalPolar -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 在每个边界点构造一个共同的短极坐标图。全部最短向量一一覆盖闭球。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance ballTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


def IsPoleBall {p : (I7).boundary M} (c : Dir) (f : Polar (Space 7) p) (r : ℝ) : Prop :=
  0 < r ∧ f.toFlow.D = f.T ∧ BijOn f.F f.T (closedBall (p:M) r) ∧
    (∀ z ∈ f.T, z ≠ 0 → 0 < inner ℝ z (c:Space 7)) ∧
    (∀ u v, f.G 0 u v = inner ℝ u v)

theorem ball_of_radius {p : (I7).boundary M} {G : Space 7 → Form (Space 7)}
    {L : Space 7 ≃L[ℝ] Space 7} {r : ℝ} {c : Dir}
    {d : NormalDisk G (extChartAt I7 (p:M) (p:M))}
    (he : EqOn G (metricIn I7 (p:M)) (range I7))
    (hL : ∀ a b, G (extChartAt I7 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (ha : ∀ z, inner ℝ z (c:Space 7) = ‖height7.raw (p:M)‖⁻¹ * height7.h (L z))
    (a : d.Radius L height7.h r)
    (hs : ((extChartAt I7 (p:M)).symm ∘ d.map L) '' d.domain L r = closedBall (p:M) r) :
    IsPoleBall c (a.polar he height7.model hL) r := by
  have hi := a.injective he height7.model hL
  rw [a.shortest] at hi
  refine ⟨a.pos,a.shortest he height7.model hL,
    ⟨mapsTo_iff_image_subset.mpr hs.le,hi,hs.ge⟩,?_,?_⟩
  · intro z hz hn
    rw [ha]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (height7.raw_ne _))) (a.inward z hz hn)
  · intro u v
    change G (d.map L 0) (fderiv ℝ (d.map L) 0 u) (fderiv ℝ (d.map L) 0 v) = _
    rw [d.zero,(d.strict L).hasFDerivAt.fderiv]
    exact hL u v

theorem local_polar7 (hc : (height7.boundaryForm M).lower 1) (p : (I7).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 7) p) (r : ℝ), IsPoleBall c f r := by
  haveI : IsContMDiffRiemannianBundle I7 (↑(3:ℕ)) (Space 7)
      (fun y : M => TangentSpace I7 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  obtain ⟨d⟩ := normal_disk hg (by simpa using hd)
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨r,a⟩ := d.radius L he height7.model (height7.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨s,b,hs⟩ := a.covers
  exact ⟨_,s,ball_of_radius he hL ha b hs⟩

end BoundaryArea.Seven
end
end

/-! ## Capture -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 一个极点、一张图、一个共同半径，同时记录所有全局最短路的初始方向。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance seedTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


def Captures {p : (I7).boundary M} (c : Dir) (f : Polar (Space 7) p) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ {l : ℝ}, 0 < l → ∀ γ : ℝ → M, UnitSegment γ l → γ 0 = (p:M) →
    ∃ θ ∈ facing c, ∀ t ∈ Icc 0 (min l δ),
      t • (θ:Space 7) ∈ f.T ∧ γ t = f.F (t • (θ:Space 7))

theorem capture_of_radius {p : (I7).boundary M} {G : Space 7 → Form (Space 7)}
    {L : Space 7 ≃L[ℝ] Space 7} {r : ℝ} {c : Dir}
    {d : NormalDisk G (extChartAt I7 (p:M) (p:M))}
    (he : EqOn G (metricIn I7 (p:M)) (range I7))
    (hL : ∀ a b, G (extChartAt I7 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (ha : ∀ z, inner ℝ z (c:Space 7) = ‖height7.raw (p:M)‖⁻¹ * height7.h (L z))
    (a : d.Radius L height7.h r)

    (hd : ContDiffAt ℝ 3 G (extChartAt I7 (p:M) (p:M)))
    (hb : Bent G height7.h (extChartAt I7 (p:M) (p:M))) :
    ∃ δ, Captures c (a.polar he height7.model hL) δ := by
  obtain ⟨R,hR,h⟩ := d.start_ray he hd height7.model (height7.zero_height p) hb
  let δ := min r R
  have hδ : 0 < δ := lt_min a.pos hR
  refine ⟨δ,hδ,?_⟩
  intro l hl γ hγ h₀
  have hu : Icc 0 (min l δ) ⊆ Icc 0 l := Icc_subset_Icc_right (min_le_left _ _)
  obtain ⟨w,hw,hv,hs⟩ := h (min l δ) ⟨lt_min hl hδ,(min_le_right _ _).trans (min_le_right _ _)⟩
    γ (fun s h₁ t h₂ => hγ s (hu h₁) t (hu h₂)) h₀
  let u := L.symm w
  have heq : L u = w := L.apply_symm_apply _
  have hn : ‖u‖ = 1 := by
    have hh := hL u u
    rw [heq,hw,real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,norm_nonneg u]
  refine ⟨⟨u,mem_sphere_zero_iff_norm.mpr hn⟩,?_,?_⟩
  · change 0 < inner ℝ u (c:Space 7)
    rw [ha,heq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (height7.raw_ne _))) hv
  · intro t ht
    obtain ⟨ht',hh⟩ := hs t ht
    have he' : d.map L (t • u) = extChartAt I7 (p:M) (γ t) := by
      change d.e (L (t • u)) = _
      rw [map_smul,heq,hh]
    refine ⟨⟨?_,?_⟩,?_⟩
    · change t • u ∈ closedBall (0:Space 7) r
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hn,mul_one]
      exact ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    · change d.map L (t • u) ∈ range I7
      rw [he']; exact mem_range_self _
    · change γ t = (extChartAt I7 (p:M)).symm (d.map L (t • u))
      rw [he',PartialEquiv.left_inv _ ht']

end BoundaryArea.Seven
end
end

/-! ## PoleTrajectory -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 径向重参数化把整条给定的单位速最短路嵌入逐点闭的轨道集合。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M]

    {p : (I7).boundary M} {c : Dir} {f : Polar (Space 7) p} {δ : ℝ}

theorem Captures.trajectory (a : Captures c f δ) {γ : ℝ → M} {l : ℝ}
    (hl : 0 < l) (h : UnitSegment γ l) (h₀ : γ 0 = (p:M)) :
    ∃ θ ∈ facing c, f.toFlow.Continues δ (l • (θ:Space 7)) (fun s => γ (s*l)) := by
  obtain ⟨θ,hθ,hγ⟩ := a.2 hl γ h h₀
  have hn : ‖l • (θ:Space 7)‖ = l := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,Angle.unit,mul_one]
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : t*l ∈ Icc 0 l :=
    ⟨mul_nonneg ht.1 hl.le,mul_le_of_le_one_left hl.le ht.2⟩
  refine ⟨θ,hθ,by simpa only [zero_mul] using h₀,?_,?_⟩
  · intro s hs t ht
    rw [h _ (hm s hs) _ (hm t ht),← sub_mul,abs_mul,abs_of_pos hl,hn]
  · intro s hs hh
    rw [hn] at hh
    rw [smul_smul]
    exact hγ _ ⟨(hm s hs).1,le_min (hm s hs).2 hh.le⟩

theorem IsPoleBall.trajectory {r : ℝ} (b : IsPoleBall c f r)
    {z : Space 7} (hz : z ∈ f.T) :
    f.toFlow.Continues δ z (fun t => f.F (t • z)) := by
  have hd : z ∈ f.toFlow.D := by rwa [b.2.1]
  refine ⟨by rw [zero_smul,f.origin],?_,?_⟩
  · exact fun _ hs _ ht => f.toFlow.straight hd hs ht
  · exact fun s hs _ => ⟨f.star _ hz s hs,rfl⟩

theorem IsPoleBall.origin_mem {r : ℝ} (b : IsPoleBall c f r) : (0:Space 7) ∈ f.T := by
  obtain ⟨z,hz,_⟩ := b.2.2.1.surjOn (mem_closedBall_self b.1.le)
  simpa only [zero_smul] using f.star z hz 0 (left_mem_Icc.mpr zero_le_one)

end BoundaryArea.Seven
end
end

/-! ## Continuation -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 将共同短图推广为所有最短方向上的连续端点映射。长射线的拉回度量另需构造。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M]

    {p : (I7).boundary M} {c : Dir} {f : Polar (Space 7) p} {δ : ℝ}


structure IsContinuation (c : Dir) (f : Polar (Space 7) p) (F : Flow (Space 7) (p:M)) : Prop where
  shortest : F.D = F.T
  contains : f.T ⊆ F.T
  agrees : EqOn F.F f.F f.T
  near : ∀ᶠ z in 𝓝[F.T] (0:Space 7), z ∈ f.T
  inward : ∀ z ∈ F.T, z ≠ 0 → 0 < inner ℝ z (c:Space 7)
  realizes : ∀ {l : ℝ}, 0 < l → ∀ γ : ℝ → M, UnitSegment γ l → γ 0 = (p:M) →
    ∃ θ ∈ facing c, l • (θ:Space 7) ∈ F.T ∧
      ∀ t ∈ Icc 0 l, F.F (t • (θ:Space 7)) = γ t

variable [CompactSpace M]

theorem continuation {r : ℝ} (h : IsPoleBall c f r) (a : Captures c f δ)
    (hs : f.toFlow.Single δ) : IsContinuation c f (hs.globalFlow h.origin_mem) := by
  have hδ := a.1
  refine ⟨hs.all_shortest h.origin_mem,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact f.toFlow.mem_vectors.mpr ⟨_,h.trajectory hz⟩
  · intro z hz
    have hh := (h.trajectory hz).endpoint hs
    rw [one_smul] at hh
    exact hh
  · change ∀ᶠ z in 𝓝[f.toFlow.vectors δ] (0:Space 7), z ∈ f.T
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:Space 7) hδ)]
      with z hz hn
    obtain ⟨γ,hγ⟩ := f.toFlow.mem_vectors.mp hz
    rw [mem_ball,dist_zero_right] at hn
    simpa only [one_smul] using (hγ.germ 1 (right_mem_Icc.mpr zero_le_one) (by rwa [one_mul])).1
  · intro z hz hne
    obtain ⟨γ,hγ⟩ := f.toFlow.mem_vectors.mp hz
    have hn := norm_pos_iff.mpr hne
    obtain ⟨t,ht,hlt⟩ := exists_between (lt_min zero_lt_one (div_pos hδ hn))
    have hu := (hγ.germ t ⟨ht.le,hlt.le.trans (min_le_left _ _)⟩
      ((lt_div_iff₀ hn).mp (hlt.trans_le (min_le_right _ _)))).1
    have hw := h.2.2.2.1 _ hu (smul_ne_zero ht.ne' hne)
    rw [real_inner_smul_left] at hw
    exact pos_of_mul_pos_right hw ht.le
  · intro l hl γ hγ h₀
    obtain ⟨θ,hθ,hc⟩ := a.trajectory hl hγ h₀
    refine ⟨θ,hθ,f.toFlow.mem_vectors.mpr ⟨_,hc⟩,?_⟩
    intro t ht
    have ht' : t/l ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩
    have hh := hc.along hs ht'
    rw [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh
    exact hh

end BoundaryArea.Seven
end
end

/-! ## SegmentGeodesic -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 最短路在开区间上具有单位速度，并在每一张图中满足测地线方程。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem segment_geodesic (h : UnitSegment γ L) (ht : t ∈ Ioo 0 L)
    (hi : MapsTo γ (Ioo 0 L) (I.interior M)) :
    InCharts I γ (fun s => mfderiv 𝓘(ℝ) I γ s 1) t ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ ‖mfderiv 𝓘(ℝ) I γ t 1‖^2 = 1 ∧
      ContDiffAt ℝ 2 (extChartAt I (γ t) ∘ γ) t := by
  let p := γ t
  let x := extChartAt I p p
  let G := metricIn I p
  obtain ⟨d,w,hw,ha⟩ := interior_radial h ht (hi ht)
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp (hi ht))
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) d.metric.pos (by norm_num; exact hg) w
  norm_num only [Nat.cast_ofNat] at hΦ
  let f := fun s : ℝ => ((x,w),s-t)
  have hf : ContDiff ℝ 2 f := contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  have hf₀ : f t = ((x,w),0) := by simp [f]
  have hl : Tendsto f (𝓝 t) (𝓝 ((x,w),0)) := by
    rw [← hf₀]; exact hf.continuous.tendsto _
  have he : Tendsto (fun s => (w,s-t)) (𝓝 t) (𝓝 (w,0)) := by
    simpa using (continuous_const (y:=w) |>.prodMk (continuous_id.sub (continuous_const (y:=t)))).tendsto t
  have hh := hΦ.mono fun _ hs => And.intro (hs.1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)) hs.2
  let c := fun s => (Φ (f s)).1
  let v := fun s => (Φ (f s)).2
  have hk : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] c := by
    filter_upwards [ha,he.eventually (d.germ.agrees hh)] with s hs hg'
    exact hs.trans hg'
  have hreg : ContDiffAt ℝ 2 c t := by
    have hc : ContDiffAt ℝ 2 Φ (f t) := by rw [hf₀]; exact hΦ.self_of_nhds.1
    exact (hc.comp t hf.contDiffAt).fst
  have heq : ∀ᶠ s in 𝓝 t, GeodesicAt G c v s := by
    filter_upwards [hl.eventually hΦ] with s hs
    have hb : HasDerivAt (fun u => u-t) (1:ℝ) s := (hasDerivAt_id' s).sub_const t
    exact ⟨by simpa only [one_smul] using hs.2.2.1.scomp s hb,
      by simpa only [one_smul] using hs.2.2.2.scomp s hb⟩
  have h₀ : Φ (f t) = (x,w) := by rw [hf₀]; exact hΦ.self_of_nhds.2.1
  have hspeed : G (c t) (v t) (v t) = 1 := by simp only [c,v,h₀]; exact hw
  haveI : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  have hc := h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hgeo : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ (extChartAt I p).source ∧
      γ s ∈ I.interior M ∧ extChartAt I p (γ s) = c s ∧ GeodesicAt (metricIn I p) c v s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I) p),
      hk,heq] with s hs hsrc he' hg'
    exact ⟨h.cont.continuousAt (Icc_mem_nhds hs.1 hs.2),hsrc,hi hs,he',hg'⟩
  obtain ⟨hc',hm,hn⟩ := actual_velocity hgeo hspeed
  exact ⟨hc',hm,hn,hreg.congr_of_eventuallyEq hk⟩

end BoundaryArea.LC
end
end

/-! ## GlobalSeven -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 给定极点和同一内法向坐标，在整个最短向量域构造端点映射，覆盖流形的每个点。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance globalTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I7).boundary M} {c : Dir} {f : Polar (Space 7) p} {F : Flow (Space 7) (p:M)}

omit [IsManifold I7 3 M] [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]
    [IsRiemannianManifold I7 M] in
theorem IsContinuation.origin_chart {r : ℝ} (h : IsContinuation c f F) (b : IsPoleBall c f r) :
    ∃ (g : Space 7 → Space 7) (L : Space 7 ≃L[ℝ] Space 7) (u : M → Space 7),
      HasStrictFDerivAt g (L : Space 7 →L[ℝ] Space 7) 0 ∧
      ∀ᶠ z in 𝓝[F.D] (0:Space 7), g z = u (F.F z) := by
  obtain ⟨g,L,u,hg,hu⟩ := f.originChart
  rw [b.2.1] at hu
  refine ⟨g,L,u,hg,?_⟩
  rw [h.shortest]
  filter_upwards [h.near, (eventually_nhdsWithin_iff.mp hu).filter_mono
    (nhdsWithin_le_nhds (s:=F.T))] with z hz he
  rw [h.agrees hz]
  exact he hz

variable [CompactSpace M]

theorem global_flow7 (hc : (height7.boundaryForm M).lower 1) (p : (I7).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 7) p) (r : ℝ) (F : Flow (Space 7) (p:M)),
      IsPoleBall c f r ∧ IsContinuation c f F ∧ F.F '' F.D = univ := by
  haveI : IsContMDiffRiemannianBundle I7 (↑(3:ℕ)) (Space 7)
      (fun y : M => TangentSpace I7 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I7 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  have hb := height_bent hc p he hg
  obtain ⟨R,a⟩ := d.radius L he height7.model (height7.zero_height p) hb hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height7.model hL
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

theorem IsContinuation.chord (h : IsContinuation c f F) (hc : (height7.boundaryForm M).lower 1)
    {q : M} (hq : (p:M) ≠ q) :
    let l := dist (p:M) q
    ∃ θ ∈ facing c, l • (θ:Space 7) ∈ F.D ∧ F.F (l • (θ:Space 7)) = q ∧
      let γ := fun t : ℝ => F.F (t • (θ:Space 7))
      UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I7).interior M) ∧
      ∀ t ∈ Ioo 0 l, InCharts I7 γ (fun s => mfderiv 𝓘(ℝ) I7 γ s 1) t ∧
        MDifferentiableAt 𝓘(ℝ) I7 γ t ∧ ‖mfderiv 𝓘(ℝ) I7 γ t 1‖^2 = 1 ∧
        ContDiffAt ℝ 2 (extChartAt I7 (γ t) ∘ γ) t := by
  obtain ⟨γ,h₀,h₁,hγ,hi⟩ := unit_segment (wall_short hc) hq
  obtain ⟨θ,hθ,ht,hf⟩ := h.realizes (dist_pos.mpr hq) γ hγ h₀
  let σ := fun t : ℝ => F.F (t • (θ:Space 7))
  have hu : UnitSegment σ (dist (p:M) q) := by
    intro s hs t ht'
    unfold σ
    rw [hf s hs,hf t ht']
    exact hγ s hs t ht'
  have hm : MapsTo σ (Ioo 0 (dist (p:M) q)) ((I7).interior M) := by
    intro t ht'
    unfold σ
    rw [hf t (Ioo_subset_Icc_self ht')]
    exact hi ht'
  refine ⟨θ,hθ,by rwa [h.shortest],(hf _ (right_mem_Icc.mpr dist_nonneg)).trans h₁,hu,hm,?_⟩
  exact fun _ h' => segment_geodesic hu h' hm

end BoundaryArea.Seven
end
end

/-! ## BoundaryExit -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 固定初方向后至多有一个不同于极点的最短边界端点。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance returnTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I7).boundary M} {c : Dir} {f : Polar (Space 7) p} {F : Flow (Space 7) (p:M)}


def Hits (F : Flow (Space 7) (p:M)) (θ : Dir) (x : (I7).boundary M) : Prop :=
  0 < dist (p:M) (x:M) ∧ dist (p:M) (x:M) • (θ:Space 7) ∈ F.D ∧
    F.F (dist (p:M) (x:M) • (θ:Space 7)) = (x:M)

namespace Hits
variable {θ : Dir} {x y : (I7).boundary M}

theorem length_le (hc : (height7.boundaryForm M).lower 1) (hx : Hits F θ x) (hy : Hits F θ y) :
    dist (p:M) (x:M) ≤ dist (p:M) (y:M) := by
  by_contra! h
  let a := dist (p:M) (y:M)
  let b := dist (p:M) (x:M)
  have ht : a/b ∈ Ioo (0:ℝ) 1 := ⟨div_pos hy.1 hx.1,(div_lt_one hx.1).mpr h⟩
  have hθ : (θ:Space 7) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have he := F.before (wall_short hc) _ hx.2.1 (smul_ne_zero hx.1.ne' hθ) _ ht
  rw [smul_smul,div_mul_cancel₀ _ hx.1.ne',hy.2.2] at he
  have hb : (y:M) ∈ ((I7).interior M)ᶜ := by
    rw [ModelWithCorners.compl_interior]
    exact y.property
  exact hb he

theorem unique (hc : (height7.boundaryForm M).lower 1) (hx : Hits F θ x) (hy : Hits F θ y) :
    x = y := by
  have he := (hx.length_le hc hy).antisymm (hy.length_le hc hx)
  have hh := hx.2.2
  rw [he,hy.2.2] at hh
  exact Subtype.ext hh.symm

omit [IsManifold I7 3 M] [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]
    [IsRiemannianManifold I7 M] in
theorem inward (h : IsContinuation c f F) (hx : Hits F θ x) : θ ∈ facing c := by
  have hθ : (θ:Space 7) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hi := h.inward _ hx.2.1.1 (smul_ne_zero hx.1.ne' hθ)
  rw [real_inner_smul_left] at hi
  exact pos_of_mul_pos_right hi hx.1.le

end Hits

open Classical in
def exitPoint (F : Flow (Space 7) (p:M)) (θ : Dir) : (I7).boundary M :=
  if h : ∃ x, Hits F θ x then h.choose else p

theorem exit_eq (hc : (height7.boundaryForm M).lower 1) {θ : Dir} {x : (I7).boundary M}
    (hx : Hits F θ x) : exitPoint F θ = x := by
  have he : ∃ y, Hits F θ y := ⟨x,hx⟩
  rw [exitPoint,dif_pos he]
  exact he.choose_spec.unique hc hx

theorem exit_onto [CompactSpace M] (hc : (height7.boundaryForm M).lower 1)
    (h : IsContinuation c f F) :
    SurjOn (exitPoint F) (facing c) ({p}ᶜ : Set ((I7).boundary M)) := by
  intro x hx
  have hne : (p:M) ≠ (x:M) := fun he => hx (Subtype.ext he.symm)
  obtain ⟨θ,hθ,hm,he,_⟩ := h.chord hc hne
  exact ⟨θ,hθ,exit_eq hc ⟨dist_pos.mpr hne,hm,he⟩⟩

end BoundaryArea.Seven
end
end

/-! ## MeasurableExit -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 用距离极点至少为正数的闭图证明边界端点映射的 Borel 可测性。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

local instance exitTwo : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I7).boundary M} {c : Dir} {f : Polar (Space 7) p} {F : Flow (Space 7) (p:M)}


variable [CompactSpace M]

omit [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]
    [IsRiemannianManifold I7 M] [RiemannianBundle (fun y : M => TangentSpace I7 y)] in
theorem closed_hits {A : Set ((I7).boundary M)} (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε) :
    IsClosed {θ : Dir | ∃ x ∈ A, ε ≤ dist (p:M) (x:M) ∧ Hits F θ x} := by
  haveI : CompactSpace ((I7).boundary M) := by
    have hc : IsClosed ((I7).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I7 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp hc.isCompact
  let S := Dir × (I7).boundary M
  let l := fun z : S => dist (p:M) (z.2:M)
  let B := fun z : S => l z • (z.1:Space 7)
  have hy : Continuous (fun z : S => (z.2:M)) := continuous_subtype_val.comp continuous_snd
  have hl : Continuous l := continuous_const.dist hy
  have hb : Continuous B := hl.smul (continuous_subtype_val.comp continuous_fst)
  let T := B ⁻¹' F.D
  have ht : ContinuousOn (fun z : S => F.F (B z)) T :=
    (F.cont.mono inter_subset_left).comp hb.continuousOn (mapsTo_preimage _ _)
  let U := T ∩ (fun z : S => dist (F.F (B z)) (z.2:M)) ⁻¹' {0}
  have hu : IsClosed U := (continuous_dist.comp_continuousOn (ht.prodMk hy.continuousOn))
    |>.preimage_isClosed_of_isClosed (F.closed_D.preimage hb) isClosed_singleton
  let V := (Prod.snd ⁻¹' A) ∩ {z : S | ε ≤ l z} ∩ U
  have hv : IsClosed V :=
    ((hA.preimage continuous_snd).inter (isClosed_le continuous_const hl)).inter hu
  suffices he : {θ : Dir | ∃ x ∈ A, ε ≤ dist (p:M) (x:M) ∧ Hits F θ x} = Prod.fst '' V by
    rw [he]; exact isClosedMap_fst_of_compactSpace _ hv
  ext θ
  constructor
  · rintro ⟨x,hx,h₁,h₂⟩
    exact ⟨(θ,x),⟨⟨hx,h₁⟩,h₂.2.1,dist_eq_zero.mpr h₂.2.2⟩,rfl⟩
  · rintro ⟨⟨u,x⟩,⟨⟨hx,h₁⟩,h₂,h₃⟩,he⟩
    change u = θ at he
    subst u
    exact ⟨x,hx,h₁,hε.trans_le h₁,h₂,dist_eq_zero.mp h₃⟩

omit [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]
    [IsRiemannianManifold I7 M] [RiemannianBundle (fun y : M => TangentSpace I7 y)] in
theorem measurable_hits {A : Set ((I7).boundary M)} (hA : IsClosed A) :
    MeasurableSet {θ : Dir | ∃ x ∈ A, Hits F θ x} := by
  let S := fun n : ℕ => {θ : Dir | ∃ x ∈ A, (1:ℝ) / (n+1) ≤ dist (p:M) (x:M) ∧ Hits F θ x}
  have he : {θ : Dir | ∃ x ∈ A, Hits F θ x} = ⋃ n : ℕ, S n := by
    ext θ
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt h.1
      exact ⟨n,x,hx,hn.le,h⟩
    · rintro ⟨n,x,hx,_,h⟩
      exact ⟨x,hx,h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (closed_hits (F:=F) hA (ε:=1/((n:ℝ)+1)) (by positivity)).measurableSet

variable [MeasurableSpace M] [BorelSpace M]

theorem measurable_exit (hc : (height7.boundaryForm M).lower 1) : Measurable (exitPoint F) := by
  apply measurable_of_isClosed
  intro A hA
  let S := {θ : Dir | ∃ x ∈ A, Hits F θ x}
  let D := {θ : Dir | ∃ x ∈ (univ : Set ((I7).boundary M)), Hits F θ x}
  have hS : MeasurableSet S := measurable_hits hA
  have hD : MeasurableSet D := measurable_hits isClosed_univ
  have hsub : S ⊆ exitPoint F ⁻¹' A := by
    rintro θ ⟨x,hx,he⟩
    rw [mem_preimage,exit_eq hc he]
    exact hx
  have hz (θ : Dir) (h : θ ∉ D) : exitPoint F θ = p := by
    have hn : ¬∃ x, Hits F θ x := by
      rintro ⟨x,hx⟩
      exact h ⟨x,mem_univ _,hx⟩
    rw [exitPoint,dif_neg hn]
  have hm (θ : Dir) (ha : θ ∈ exitPoint F ⁻¹' A) (hd : θ ∈ D) : θ ∈ S := by
    obtain ⟨x,_,hx⟩ := hd
    rw [mem_preimage,exit_eq hc hx] at ha
    exact ⟨x,ha,hx⟩
  by_cases hp : p ∈ A
  · have he : exitPoint F ⁻¹' A = S ∪ Dᶜ := by
      refine Set.Subset.antisymm (fun θ ha => ?_) (union_subset hsub ?_)
      · by_cases h : θ ∈ D
        · exact Or.inl (hm θ ha h)
        · exact Or.inr h
      · intro θ hh
        rwa [mem_preimage,hz θ hh]
    rw [he]
    exact hS.union hD.compl
  · have he : exitPoint F ⁻¹' A = S := by
      refine Set.Subset.antisymm (fun θ ha => hm θ ha ?_) hsub
      by_contra hh
      rw [mem_preimage,hz θ hh] at ha
      exact hp ha
    rwa [he]

end BoundaryArea.Seven
end
end

/-! ## RiemannTensor -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 实际切空间上的 (1,3) 型曲率张量及其坐标无关性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def riemann (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  liftAt I x x (curvatureOn (metricIn I x) (range I) (extChartAt I x x)
    (coframe I x u) (coframe I x v) (coframe I x w))

def riemannTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ (fun u v =>
      { toFun := riemann I x u v
        map_add' := by intro w z; simp only [riemann,map_add]
        map_smul' := by intro a w; simp only [riemann,map_smul,RingHom.id_apply] } :
      TangentSpace I x → TangentSpace I x → TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (by
      intro u v w; apply LinearMap.ext; intro z
      change riemann I x (u+v) w z = riemann I x u w z + riemann I x v w z
      rw [riemann,riemann,riemann,map_add,map_add,add_apply,add_apply,map_add])
    (by
      intro a u v; apply LinearMap.ext; intro z
      change riemann I x (a • u) v z = a • riemann I x u v z
      rw [riemann,riemann,map_smul,map_smul,smul_apply,smul_apply,map_smul])
    (by
      intro u v w; apply LinearMap.ext; intro z
      change riemann I x u (v+w) z = riemann I x u v z + riemann I x u w z
      rw [riemann,riemann,riemann,map_add,map_add,add_apply,map_add])
    (by
      intro a u v; apply LinearMap.ext; intro z
      change riemann I x u (a • v) z = a • riemann I x u v z
      rw [riemann,riemann,map_smul,map_smul,smul_apply,map_smul])

theorem operator_riemann (x : M) (u v : TangentSpace I x) :
    operator I x v u = riemannTensor I x u v v := rfl

end BoundaryArea.LC

namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p x : M}

theorem riemann_in_chart (hp : x ∈ (extChartAt I p).source) (u v w : E) :
    riemannTensor I x (liftAt I p x u) (liftAt I p x v) (liftAt I p x w) =
      liftAt I p x (curvatureOn (metricIn I p) (range I) (extChartAt I p x) u v w) := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hl (a : E) : coframe I x (liftAt I p x a) = tangentCoordChange I p x x a := by
    rw [← lift_change hp hx]
    exact (coframe I x).apply_symm_apply _
  change riemann I x _ _ _ = _
  rw [riemann,hl,hl,hl,curvature_change hp hx,lift_change hp hx]

end BoundaryArea.LC
end
end

/-! ## ChartCurvature -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 任一固定图中得到的径向矩阵都是原流形曲率张量的矩阵，包括边界处。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Seven Radial

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 7) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 (Space 7) (fun x : M => TangentSpace I x)]

theorem chart_represents {p : M} {z v : Space 7} {e : Fin 6 → Space 7}
    {G : Space 7 → Form (Space 7)} (he : EqOn G (metricIn I p) (range I))
    (ht : z ∈ (extChartAt I p).target) (hg : MetricAt G z)
    (ho : Ortho (G z) (Fin.cons v e)) :
    (ofMetric I M).represents ((extChartAt I p).symm z) (sectionMatrix G z v e) := by
  let φ := extChartAt I p
  let y := φ.symm z
  have hp : y ∈ φ.source := φ.map_target ht
  have hr : extChartAt I p y = z := φ.right_inv ht
  have hz : z ∈ range I := by rw [← hr]; exact mem_range_self _
  let a : Fin 7 → TangentSpace I y := fun i => liftAt I p y ((Fin.cons v e : Fin 7 → Space 7) i)
  have hi (u w : Space 7) : inner ℝ (liftAt I p y u) (liftAt I p y w) = G z u w := by
    rw [he hz]
    rfl
  refine ⟨a,orthonormal_iff_ite.mpr ?_,?_⟩
  · intro i j
    exact (hi _ _).trans (ho i j)
  · intro i j
    change G z (tensor G z (e j) v v) (e i) = inner ℝ (operator I y (a 0) (a j.succ)) (a i.succ)
    simp only [a,Fin.cons_zero,Fin.cons_succ]
    rw [operator_riemann,riemann_in_chart hp,hi,hr,curvature_extension he I.uniqueDiffOn hz hg]
    rfl

end BoundaryArea.LC
end
end
