import Eight.Origin


attribute [local irreducible] Matrix.detRowAlternating

/-! ## BoundaryLaunch -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 真实边界点与内向单位切向量确定一组局部测地线与角变分数据。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]


structure InwardFlow (p : (𝓡∂ 8).boundary M) (w : TangentSpace (𝓡∂ 8) (p:M)) where
  G : Space 8 → Form (Space 8)
  Φ : Flow8
  e : Fin 7 → Space 8
  F : Fin 7 → ℝ → Space 8
  agree : EqOn G (metricIn (𝓡∂ 8) (p:M)) (range (𝓡∂ 8))
  smooth : ContDiffAt ℝ 3 G (extChartAt (𝓡∂ 8) (p:M) (p:M))
  launched : Launched G Φ (extChartAt (𝓡∂ 8) (p:M) (p:M)) (coframe (𝓡∂ 8) (p:M) w) e F
  inward : ∀ᶠ z in 𝓝 ((extChartAt (𝓡∂ 8) (p:M) (p:M),coframe (𝓡∂ 8) (p:M) w),(0:ℝ)),
    0 ≤ height8.h z.1.1 → 0 < z.2 → follows (𝓡∂ 8) (p:M) Φ z

theorem inward_flow [IsContMDiffRiemannianBundle (𝓡∂ 8) 4 (Space 8)
    (fun y : M => TangentSpace (𝓡∂ 8) y)]
    {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (hu : ‖w‖ = 1)
    (hw : inner ℝ (height8.normal (p:M)) w < 0) : Nonempty (InwardFlow p w) := by
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 8) (↑(3+1:ℕ)) (Space 8)
      (fun y : M => TangentSpace (𝓡∂ 8) y) := by norm_num; infer_instance
  obtain ⟨G,Φ,he,hg,hd,h⟩ := boundary_flow (n:=3) (by decide) p w hw
  obtain ⟨e,ho⟩ := chart_frame hu he
  have hr := h.mono fun _ hz => And.intro hz.1 hz.2.1
  norm_num only [Nat.cast_ofNat] at hr
  obtain ⟨F,hf⟩ := launch_frame hg ho hr
  exact ⟨⟨G,Φ,e,F,he,hd.of_le (by norm_num),hf,h.mono fun _ hz => hz.2.2⟩⟩

namespace InwardFlow
variable {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (d : InwardFlow p w)

abbrev base (p : (𝓡∂ 8).boundary M) := extChartAt (𝓡∂ 8) (p:M) (p:M)
abbrev vector {p : (𝓡∂ 8).boundary M} (w : TangentSpace (𝓡∂ 8) (p:M)) :=
  coframe (𝓡∂ 8) (p:M) w
def path (t : ℝ) := (extChartAt (𝓡∂ 8) (p:M)).symm (track d.Φ (base p) (vector (p:=p) w) t)
def J := variationJ d.G d.Φ (base p) (vector (p:=p) w) d.e d.F
def V := variationV d.G d.Φ (base p) (vector (p:=p) w) d.e d.F
def K := variationK d.G d.Φ (base p) (vector (p:=p) w) d.F

theorem starts : d.path 0 = (p:M) := by
  unfold path
  rw [d.launched.origin]
  exact (extChartAt (𝓡∂ 8) (p:M)).left_inv (mem_extChartAt_source _)

theorem entered : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    follows (𝓡∂ 8) (p:M) d.Φ ((base p,vector (p:=p) w),t) := by
  have ht : Tendsto (fun t : ℝ => ((base p,vector (p:=p) w),t)) (𝓝 0) (𝓝 ((base p,vector (p:=p) w),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : base p ∈ range (𝓡∂ 8) := mem_range_self _
  rw [height8.model] at he
  filter_upwards [ht.eventually d.inward] with t h
  exact h he

end InwardFlow
end BoundaryArea.LC
end
end

/-! ## InwardCurvature -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在同一段上获得真实曲线、延拓图中的列和曲率表示，端点零也保留张量恒等式。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]

namespace InwardFlow
variable {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (d : InwardFlow p w)


def point (t : ℝ) := track d.Φ (base p) (vector (p:=p) w) t

theorem regular_metric : ∀ᶠ t in 𝓝 (0:ℝ), MetricAt d.G (d.point t) := by
  have hh : MetricAt d.G (d.point 0) := by
    unfold point
    rw [d.launched.origin]
    exact d.launched.metric
  exact d.launched.track_smooth.1.continuousAt.eventually hh.eventually

theorem fixed_columns : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin 7,
    Column d.G (d.point t) d.J (d.K t) t j :=
  d.launched.columns (by simp [Space])

variable [IsContMDiffRiemannianBundle (𝓡∂ 8) 2 (Space 8)
    (fun y : M => TangentSpace (𝓡∂ 8) y)]

theorem represents : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
    (ofMetric (𝓡∂ 8) M).represents (d.path t) (d.K t) := by
  filter_upwards [d.entered,d.regular_metric,d.launched.frame] with t ht hg ho
  intro h
  have htar : d.point t ∈ (extChartAt (𝓡∂ 8) (p:M)).target := by
    rcases h.eq_or_lt with h|h
    · subst t
      unfold point
      rw [d.launched.origin]
      exact (extChartAt (𝓡∂ 8) (p:M)).map_source (mem_extChartAt_source _)
    exact (ht h).1
  exact chart_represents d.agree htar hg ho

theorem nonnegative (hr : RicciSign (𝓡∂ 8) M) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → 0 ≤ (d.K t).trace := by
  filter_upwards [d.represents] with t ht
  exact fun h => Curvature.trace hr (ht h)

end InwardFlow
end BoundaryArea.LC
end
end

/-! ## InwardLength -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 内向短射线在闭区间上是可容许路径。由真实黎曼距离推出速度控制。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]

namespace InwardFlow
variable {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (d : InwardFlow p w)


theorem target : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
    d.point t ∈ (extChartAt (𝓡∂ 8) (p:M)).target := by
  filter_upwards [d.entered] with t hh
  intro ht
  rcases ht.eq_or_lt with h|h
  · subst t
    unfold point
    rw [d.launched.origin]
    exact (extChartAt (𝓡∂ 8) (p:M)).map_source (mem_extChartAt_source _)
  exact (hh h).1

theorem unit_speed : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    ‖mfderiv 𝓘(ℝ) (𝓡∂ 8) d.path t 1‖^2 = 1 := by
  have hh : ContDiffAt ℝ 3 d.point 0 := d.launched.track_smooth.1
  filter_upwards [d.entered,d.launched.frame,hh.eventually (by simp),
    eventually_eventually_nhds.mpr d.target] with t ht hf hd he
  intro hp
  have hc : ContinuousAt d.path t := by
    have hm : ∀ᶠ s in 𝓝 t, d.point s ∈ (extChartAt (𝓡∂ 8) (p:M)).target := by
      filter_upwards [he,Ioi_mem_nhds hp] with s hs hs'
      exact hs (le_of_lt hs')
    have hl := (contMDiffOn_extChartAt_symm (n:=3) (I:=𝓡∂ 8) (p:M)).continuousOn
    exact (hl _ (hm.self_of_nhds)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hd.continuousAt,hm⟩)
  have hv := ((ht hp).2.2.velocity hc).2
  change mfderiv 𝓘(ℝ) (𝓡∂ 8) d.path t 1 = liftAt (𝓡∂ 8) (p:M) (d.path t)
    (rate d.Φ (base p) (vector (p:=p) w) t) at hv
  rw [hv,← real_inner_self_eq_norm_sq]
  have hz : d.point t ∈ range (𝓡∂ 8) := by
    have h₀ := (extChartAt (𝓡∂ 8) (p:M)).right_inv (show d.point t ∈ _ from (ht hp).1)
    rw [← h₀]; exact mem_range_self _
  have hu := (ortho_launch hf 0).1
  change d.G (d.point t) _ _ = 1 at hu
  rw [d.agree hz] at hu
  exact hu

theorem admissible : ∃ ε : ℝ, 0 < ε ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ ε →
    Represents (𝓡∂ 8) a b d.path (fun _ => 1) := by
  have hh : ContDiffAt ℝ 3 d.point 0 := d.launched.track_smooth.1
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hh.eventually (by simp)).and (d.target.and d.unit_speed))
  refine ⟨r/2,half_pos hr,?_⟩
  intro a b ha _ hb
  have hm (t) (ht : t ∈ Icc a b) : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (ha.trans ht.1)]
    exact lt_of_le_of_lt (ht.2.trans hb) (half_lt_self hr)
  have hd : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Space 8) 1 d.point (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mpr fun t ht =>
      ((h t (hm t ht)).1.of_le (by norm_num)).contDiffWithinAt
  refine ⟨(contMDiffOn_extChartAt_symm (I:=𝓡∂ 8) (p:M)).comp hd
    (fun t ht => (h t (hm t ht)).2.1 (ha.trans ht.1)),?_⟩
  intro t ht
  rw [(h t (hm t (Ioo_subset_Icc_self ht))).2.2 (lt_of_le_of_lt ha ht.1)]
  norm_num

theorem distance [IsRiemannianManifold (𝓡∂ 8) M] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Icc 0 ε, ∀ b ∈ Icc 0 ε, dist (d.path a) (d.path b) ≤ |a-b| := by
  obtain ⟨ε,hε,h⟩ := d.admissible
  have h₀ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ε) :
      dist (d.path a) (d.path b) ≤ b-a := by
    simpa using action_bound hab continuous_const (h a b ha hab hb)
  refine ⟨ε,hε,?_⟩
  intro a ha b hb
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀ a b ha.1 h hb.2
  · rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀ b a hb.1 h ha.2

end InwardFlow
end BoundaryArea.LC
end
end

/-! ## Recenter -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 中心点在内点时，将固定图上的延拓度量变分转入该点的首选图。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Column.recenter {p : M} {z : E} {g : E → Form E}
    {m : ℕ} {J : ℝ → Mat m} {K : Mat m} {t : ℝ} {j : Fin m}
    (h : Column g z J K t j) (he : EqOn g (metricIn I p) (range I))
    (hg : MetricAt g z) (hy : z ∈ (extChartAt I p).target)
    (hi : (extChartAt I p).symm z ∈ I.interior M) :
    let q := (extChartAt I p).symm z
    Column (metricIn I q) (extChartAt I q q) J K t j := by
  let q := (extChartAt I p).symm z
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
  have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hx : extChartAt I p q = z := (extChartAt I p).right_inv hy
  have hn := interior_chart hp hi
  have hs := chart_pulls hp hq hn
  have ht := (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  have hk := metric_on_chart hq (interior_chart hq hi)
  rw [hx] at hs ht hn
  have hu : Pulls T g (metricIn I q) z := by
    unfold Pulls at hs ⊢
    filter_upwards [hs,mem_interior_iff_mem_nhds.mp hn] with y hy' hr
    rw [he hr]
    exact hy'
  exact h.push hu hg hk ht

end BoundaryArea.LC
end
end

/-! ## InwardColumns -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 完成原接口 Eight.Columns 需要的所有字段。长度为任意充分小的正数。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]

namespace InwardFlow
variable {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (d : InwardFlow p w)

variable [IsContMDiffRiemannianBundle (𝓡∂ 8) 2 (Space 8)
    (fun y : M => TangentSpace (𝓡∂ 8) y)]

theorem centered : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    d.path t ∈ (𝓡∂ 8).interior M ∧ ∀ j : Fin 7,
      Column (metricIn (𝓡∂ 8) (d.path t)) (extChartAt (𝓡∂ 8) (d.path t) (d.path t))
        d.J (d.K t) t j := by
  filter_upwards [d.entered,d.fixed_columns,d.regular_metric] with t h hf hg
  intro ht
  have hh := h ht
  exact ⟨hh.2.1,fun j => (hf j).recenter d.agree hg hh.1 hh.2.1⟩

theorem columns : ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ c : Columns (𝓡∂ 8) d.path L,
    c.K = d.K ∧ EqOn c.J d.J (Icc 0 L) ∧ EqOn c.V d.V (Icc 0 L) ∧
    (∀ s ∈ Ioc 0 L, 0 < (c.J s).det) ∧
    (∀ s ∈ Ioc 0 L, follows (𝓡∂ 8) (p:M) d.Φ ((base p,vector (p:=p) w),s)) ∧
    ∀ s ∈ Icc 0 L, (ofMetric (𝓡∂ 8) M).represents (d.path s) (c.K s) := by
  obtain ⟨ε,hε,ha⟩ := d.launched.variation (by simp [Space]) d.smooth
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp (d.centered.and (d.entered.and d.represents))
  refine ⟨min ε (r/2),lt_min hε (half_pos hr),?_⟩
  intro L hL
  have hb (s) (hs : s ∈ Icc 0 L) : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans (hL.2.trans (min_le_right _ _))) (half_lt_self hr)
  obtain ⟨v,hk,hj,hv,hpos⟩ := ha L ⟨hL.1,hL.2.trans (min_le_left _ _)⟩
  have hinside (s) (hs : s ∈ Ioo 0 L) := (hh s (hb s (Ioo_subset_Icc_self hs))).1 hs.1
  have hp (s) (hs : s ∈ Icc 0 L) : (ofMetric (𝓡∂ 8) M).represents (d.path s) (v.K s) := by
    rw [hk]
    exact (hh s (hb s hs)).2.2 hs.1
  refine ⟨⟨hL.1,v.J,v.V,v.W,v.Z,v.K,v.dJ,v.dV,v.dW,v.cZ,v.cK,v.zero,v.speed,
    fun s hs => (hinside s hs).1,?_⟩,hk,hj,hv,hpos,
    fun s hs => (hh s (hb s (Ioc_subset_Icc_self hs))).2.1 hs.1,hp⟩
  intro s hs j
  have he : v.J =ᶠ[𝓝 s] d.J := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hj (Ioo_subset_Icc_self ht)
  rw [hk]
  exact ((hinside s hs).2 j).congr he

end InwardFlow
end BoundaryArea.LC
end
end

/-! ## InwardSection -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 同一条短射线上的端点图、角向矩阵、拉回度量和实际距离控制。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]

namespace InwardFlow
variable {p : (𝓡∂ 8).boundary M} {w : TangentSpace (𝓡∂ 8) (p:M)} (d : InwardFlow p w)



abbrev Chart (θ : Space 8) :=
  NormalData d.G (base p) (vector (p:=p) w) d.e θ

theorem chart {θ : Space 8} (ht : ‖θ‖ = 1) : Nonempty (d.Chart θ) := by
  have h : Module.finrank ℝ (Space 8) = 7+1 := by simp [Space]
  obtain ⟨u,ho⟩ := complete_direction ht h
  exact normal_data d.launched.metric h h ho d.launched.ortho

variable [IsContMDiffRiemannianBundle (𝓡∂ 8) 2 (Space 8)
    (fun y : M => TangentSpace (𝓡∂ 8) y)]
    [IsRiemannianManifold (𝓡∂ 8) M]

theorem section_data {θ : Space 8} (a : d.Chart θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ c : Columns (𝓡∂ 8) d.path L,
      c.K = d.K ∧ EqOn c.J d.J (Icc 0 L) ∧ EqOn c.V d.V (Icc 0 L) ∧
      (∀ s ∈ Ioc 0 L, 0 < (c.J s).det) ∧
      (∀ s ∈ Icc 0 L, a.endpoint (s • θ) = extChartAt (𝓡∂ 8) (p:M) (d.path s)) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (d.path s) (d.path t) ≤ |s-t|) ∧
      ∀ s ∈ Icc 0 L, ∀ b b' : Space 8, a.metric (s • θ) b b' = inner ℝ b b' +
        ((c.variation.A s *ᵥ projected a.u b) ⬝ᵥ (c.variation.A s *ᵥ projected a.u b') -
          projected a.u b ⬝ᵥ projected a.u b') := by
  have hr := d.launched.regular.mono fun _ h => And.intro (h.1.of_le
    (show (1:WithTop ℕ∞) ≤ 3 by norm_num)) h.2
  have hd : Module.finrank ℝ (Space 8) = 7+1 := by simp [Space]
  obtain ⟨r,hr',h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((a.ray hr).and (d.target.and (a.formula d.launched hd hd)))
  obtain ⟨δ,hδ,hc⟩ := d.columns
  obtain ⟨τ,hτ,hb⟩ := d.distance
  refine ⟨min (min δ τ) (r/2),lt_min (lt_min hδ hτ) (half_pos hr'),?_⟩
  intro L hL
  have h₁ := hL.2.trans (min_le_left _ _)
  have h₂ := hL.2.trans (min_le_right _ _)
  obtain ⟨c,hk,hj,hv,hp,_⟩ := hc L ⟨hL.1,h₁.trans (min_le_left _ _)⟩
  have hm (s) (hs : s ∈ Icc 0 L) : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans h₂) (half_lt_self hr')
  have hw : Icc 0 L ⊆ Icc 0 τ := Icc_subset_Icc_right (h₁.trans (min_le_right _ _))
  refine ⟨c,hk,hj,hv,hp,?_,fun s hs t ht => hb s (hw hs) t (hw ht),?_⟩
  · intro s hs
    have hh := h s (hm s hs)
    exact hh.1.trans ((extChartAt (𝓡∂ 8) (p:M)).right_inv (hh.2.1 hs.1)).symm
  · intro s hs b b'
    rcases hs.1.eq_or_lt with he|he
    · rw [← he,zero_smul,a.initial_metric,c.variation.initial,one_mulVec,one_mulVec,
        sub_self,add_zero]
    · exact (h s (hm s hs)).2.2 he _ ((hj hs).symm.trans (c.variation.jac s)) _ _

end InwardFlow
end BoundaryArea.LC
end
end

/-! ## DirectedLaunch -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 固定同一个延拓度量和同一个指数图，按任一内向单位方向构造角变分。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]


variable {p : (𝓡∂ 8).boundary M} {G : Space 8 → Form (Space 8)}
    [IsContMDiffRiemannianBundle (𝓡∂ 8) 2 (Space 8)
      (fun y : M => TangentSpace (𝓡∂ 8) y)]
    (d : NormalDisk G (InwardFlow.base p)) (L : Space 8 ≃L[ℝ] Space 8)

theorem directed_launch
    (he : EqOn G (metricIn (𝓡∂ 8) (p:M)) (range (𝓡∂ 8)))
    (hg : ContDiffAt ℝ 4 G (InwardFlow.base p))
    (hL : ∀ a b, G (InwardFlow.base p) (L a) (L b) = inner ℝ a b)
    {θ : Space 8} (hu : ‖θ‖ = 1) (hv : 0 < height8.h (L θ)) :
    ∃ (w : TangentSpace (𝓡∂ 8) (p:M)) (f : InwardFlow p w) (a : f.Chart θ),
      a.endpoint = d.map L ∧ a.metric = pulledMetric G (d.map L) := by
  let x := InwardFlow.base p
  let w := (coframe (𝓡∂ 8) (p:M)).symm (L θ)
  let v := coframe (𝓡∂ 8) (p:M) w
  have ha : L θ = v := ((coframe (𝓡∂ 8) (p:M)).apply_symm_apply (L θ)).symm
  rw [ha] at hv
  have hd := d.metric
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=3) (by decide) hd.pos (by norm_num; exact hg) v
  norm_num only [Nat.cast_ofNat] at hΦ
  have hr := hΦ.mono fun _ h => h.2
  have hc : ContinuousAt Φ ((x,v),0) := hΦ.self_of_nhds.1.continuousAt
  have ht : Tendsto (fun z => (Φ z).1) (𝓝 ((x,v),0)) (𝓝 x) := by
    have h₀ : Φ ((x,v),0) = (x,v) := hr.self_of_nhds.1
    simpa only [h₀] using hc.fst.tendsto
  have htar : ∀ᶠ y in 𝓝 x, y ∈ range (𝓡∂ 8) → y ∈ (extChartAt (𝓡∂ 8) (p:M)).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))

  have hin : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)),
      0 ≤ height8.h z.1.1 → 0 < z.2 → follows (𝓡∂ 8) (p:M) Φ z := by
    filter_upwards [hΦ,inward_uniform hv hc hr,ht.eventually htar,ht.eventually hd.eventually]
      with z hz hi hp hm
    intro h₀ h₁
    have h₂ : (Φ z).1 ∈ interior (range (𝓡∂ 8)) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hi h₀ h₁
    exact follows_of_extension he (hp (interior_subset h₂)) h₂ hm hz.2
  have hn : Module.finrank ℝ (Space 8) = 7+1 := by simp [Space]
  obtain ⟨u,ho⟩ := complete_direction hu hn
  let e := fun i => L (u i)
  have heq (i : Fin 8) : (Fin.cons v e : Fin 8 → Space 8) i =
      L ((Fin.cons θ u : Fin 8 → Space 8) i) := by
    cases i using Fin.cases <;> simp [e,ha]
  have hb : Ortho (G x) (Fin.cons v e) := by
    intro i j
    rw [heq,heq,hL]
    exact orthonormal_iff_ite.mp ho i j
  obtain ⟨F,hf⟩ := launch_frame hd hb hΦ
  let f : InwardFlow p w := ⟨G,Φ,e,F,he,hg.of_le (by norm_num),hf,hin⟩
  have hs : HasStrictFDerivAt d.e (ContinuousLinearMap.id ℝ (Space 8)) 0 := by
    rw [← (d.germ.derivative hd (d.smooth.differentiableAt (by norm_num))).fderiv]
    exact d.smooth.hasStrictFDerivAt (by norm_num)
  let a : f.Chart θ := ⟨u,L,d.e,ho,ha,fun _ => rfl,hL,d.source,d.germ,
    d.smooth.of_le (by norm_num),d.inverse.of_le (by norm_num),hs⟩
  exact ⟨w,f,a,rfl,rfl⟩

end BoundaryArea.LC
end
end

/-! ## DirectedData -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在固定指数图的射线上构造原证明的 Columns，并在同一闭区间上识别拉回度量。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Eight Radial
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold (𝓡∂ 8) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 8) y)]


variable {p : (𝓡∂ 8).boundary M} {G : Space 8 → Form (Space 8)}
    [IsContMDiffRiemannianBundle (𝓡∂ 8) 2 (Space 8)
      (fun y : M => TangentSpace (𝓡∂ 8) y)]
    (d : NormalDisk G (InwardFlow.base p)) (L : Space 8 ≃L[ℝ] Space 8)


variable [IsRiemannianManifold (𝓡∂ 8) M]

theorem directed_data
    (he : EqOn G (metricIn (𝓡∂ 8) (p:M)) (range (𝓡∂ 8)))
    (hg : ContDiffAt ℝ 4 G (InwardFlow.base p))
    (hL : ∀ a b, G (InwardFlow.base p) (L a) (L b) = inner ℝ a b)
    {θ : Space 8} (hu : ‖θ‖ = 1) (hv : 0 < height8.h (L θ)) :

    ∃ ε : ℝ, 0 < ε ∧ ∀ l ∈ Ioc 0 ε,
      ∃ (b : Columns (𝓡∂ 8) (fun t => (extChartAt (𝓡∂ 8) (p:M)).symm (d.map L (t • θ))) l)
        (u : Fin 7 → Space 8),
        (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
        (∀ t ∈ Icc 0 l, d.map L (t • θ) ∈ range (𝓡∂ 8)) ∧
        ∀ s ∈ Icc 0 l, ∀ y z, pulledMetric G (d.map L) (s • θ) y z = inner ℝ y z +
          ((b.variation.A s *ᵥ projected u y) ⬝ᵥ (b.variation.A s *ᵥ projected u z) -
            projected u y ⬝ᵥ projected u z) := by
  obtain ⟨w,f,a,ha,hm⟩ := directed_launch d L he hg hL hu hv
  have hr := f.launched.regular.mono fun _ h => And.intro (h.1.of_le
    (show (1:WithTop ℕ∞) ≤ 3 by norm_num)) h.2
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff_ball.mp (a.ray hr)
  obtain ⟨δ,hδ,hs⟩ := f.section_data a
  refine ⟨min δ (r/2),lt_min hδ (half_pos hr'),?_⟩
  intro l hl
  obtain ⟨c,_,_,_,hp,hx,_,hG⟩ := hs l ⟨hl.1,hl.2.trans (min_le_left _ _)⟩
  let γ := fun t : ℝ => (extChartAt (𝓡∂ 8) (p:M)).symm (d.map L (t • θ))
  have heq : EqOn γ f.path (Icc 0 l) := by
    intro t ht
    have hb : t ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (hl.2.trans (min_le_right _ _))) (half_lt_self hr')
    unfold γ
    rw [← ha,hh t hb]
    rfl
  let b : Columns (𝓡∂ 8) γ l :=
    ⟨c.length,c.J,c.V,c.W,c.Z,c.K,c.dJ,c.dV,c.dW,c.cZ,c.cK,c.zero,c.speed,
      fun t ht => by rw [heq (Ioo_subset_Icc_self ht)]; exact c.inside t ht,
      fun t ht => by rw [heq (Ioo_subset_Icc_self ht)]; exact c.family t ht⟩
  refine ⟨b,a.u,hp,?_,?_⟩
  · intro t ht
    rw [← ha,hx t ht]
    exact mem_range_self _
  · intro s ht y z
    rw [← hm]
    exact hG s ht y z

end BoundaryArea.LC
end
end

/-! ## ColumnsFlat -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在任意已构造的短射线上，由体积密度取等推出拉回度量在整段恒等。 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 2 (Space 8) (fun y : M => TangentSpace I8 y)]



theorem columns_flat (hr : RicciSign I8 M) {p : (I8).boundary M} {f : Polar (Space 8) p}
    {θ : Space 8} {l : ℝ} (b : Columns I8 (fun s => f.F (s • θ)) l)
    (hp : ∀ s ∈ Ioc 0 l, 0 < (b.J s).det) (u : Space 8 → Coeff 7)
    (hm : ∀ s ∈ Icc 0 l, ∀ y z, f.G (s • θ) y z = inner ℝ y z +
        ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) :
    (b.J l).det ≤ l^7 ∧
      ((b.J l).det = l^7 → ∀ s ∈ Icc 0 l, ∀ y z, f.G (s • θ) y z = inner ℝ y z) := by
  have hn (s) (hs : s ∈ Ioc 0 l) := (hp s hs).ne'
  let F := b.variation.frame hn
  have hc : F.RicNonneg := fun _ hs => Curvature.trace hr (b.represents hs)
  have hj : F.jac l = b.J l := b.variation.original_jac hn l
  have hl := b.length
  constructor
  · rw [← hj]
    exact F.jac_comparison hc ⟨hl.le,le_rfl⟩
  · intro h s hs y z
    have hd : F.density l = 1 := by
      rw [← hj,F.jac_det] at h
      apply mul_left_cancel₀ (pow_pos hl 7).ne'
      rw [mul_one,h]
    have ha : b.variation.A s = 1 := F.matrix_rigid hc hd hs
    rw [hm s hs,ha,one_mulVec,one_mulVec,sub_self,add_zero]

end BoundaryArea.Eight
end
end

/-! ## PolarJacobi -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从八维几何假设得到同一局部极坐标图上所有严格内向方向的比较与刚性。 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 4 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance fanTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance fanThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)

theorem polar_jacobi8 (hr : RicciSign I8 M) (hc : (height8.boundaryForm M).lower 1)
    (p : (I8).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 8) p) (r : ℝ), IsPoleBall c f r ∧ (∃ δ, Captures c f δ) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I8 (fun t => f.F (t • (θ:Space 8))) l) (u : Space 8 → Coeff 7),
          l • (θ:Space 8) ∈ f.toFlow.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, f.G (s • (θ:Space 8)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^7 ∧
          ((b.J l).det = l^7 → ∀ s ∈ Icc 0 l, s • (θ:Space 8) ∈ f.K) := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(4:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=4) (by decide) p
  have hd' : ContDiffAt ℝ 4 G (extChartAt I8 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg (hd'.of_le (by norm_num))
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨R,a⟩ := d.radius L he height8.model (height8.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height8.model hL
  refine ⟨f,r,ball_of_radius he hL ha A hs,
    capture_of_radius he hL ha A (hd'.of_le (by norm_num)) (height_bent hc p he hg),?_⟩
  intro θ hθ
  have hu := Angle.unit θ
  change 0 < inner ℝ (θ:Space 8) (c:Space 8) at hθ
  rw [ha] at hθ
  have hv := pos_of_mul_pos_right hθ (by positivity)
  obtain ⟨δ,hδ,hh⟩ := directed_data (p:=p) d L he hd' hL hu hv
  refine ⟨min δ r,⟨lt_min hδ A.pos,min_le_right _ _⟩,?_⟩
  intro l hl
  obtain ⟨b,u,hp,hx,hm⟩ := hh l ⟨hl.1,hl.2.trans (min_le_left _ _)⟩
  have hmem : ∀ s ∈ Icc 0 l, s • (θ:Space 8) ∈ f.toFlow.D := by
    intro s h
    unfold f
    rw [A.shortest]
    refine ⟨?_,hx s h⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1,hu,mul_one]
    exact h.2.trans (hl.2.trans (min_le_right _ _))
  have hf := columns_flat (f:=f) (θ:=(θ:Space 8)) hr b hp (projected u) hm
  refine ⟨b,projected u,hmem l ⟨hl.1.le,le_rfl⟩,hp,hm,hf.1,?_⟩
  exact fun hj s ht => ⟨hmem s ht,hf.2 hj s ht⟩

end BoundaryArea.Eight
end
end

/-! ## Shooting -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 共同极点下的全局最短射线、可测端点和短段 Jacobi 比较。 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 4 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance shootTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance shootThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem shooting8 (hr : RicciSign I8 M) (hc : (height8.boundaryForm M).lower 1)
    (p : (I8).boundary M) (c : Dir) :
    ∃ (f : Polar (Space 8) p) (r : ℝ) (F : Flow (Space 8) (p:M)),
      IsPoleBall c f r ∧ IsContinuation c f F ∧
      Measurable (exitPoint F) ∧ SurjOn (exitPoint F) (facing c) ({p}ᶜ : Set ((I8).boundary M)) ∧
      (∀ q : M, (p:M) ≠ q →
        let l := dist (p:M) q
        ∃ θ ∈ facing c, l • (θ:Space 8) ∈ F.D ∧ F.F (l • (θ:Space 8)) = q ∧
          let γ := fun t : ℝ => F.F (t • (θ:Space 8))
          UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I8).interior M) ∧
          ∀ t ∈ Ioo 0 l, InCharts I8 γ (fun s => mfderiv 𝓘(ℝ) I8 γ s 1) t ∧
            MDifferentiableAt 𝓘(ℝ) I8 γ t ∧ ‖mfderiv 𝓘(ℝ) I8 γ t 1‖^2 = 1 ∧
            ContDiffAt ℝ 2 (extChartAt I8 (γ t) ∘ γ) t) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I8 (fun t => F.F (t • (θ:Space 8))) l) (u : Space 8 → Coeff 7),
          l • (θ:Space 8) ∈ F.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, f.G (s • (θ:Space 8)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^7 ∧
          ((b.J l).det = l^7 → ∀ s ∈ Icc 0 l, s • (θ:Space 8) ∈ f.K) := by
  obtain ⟨f,r,h,⟨δ,ha⟩,hs⟩ := polar_jacobi8 hr hc p c
  have hu := f.toFlow.single_of_short ha.1 (wall_short hc)
  let F := hu.globalFlow h.origin_mem
  have hf : IsContinuation c f F := continuation h ha hu
  refine ⟨f,r,F,h,hf,measurable_exit hc,exit_onto hc hf,fun _ hq => hf.chord hc hq,?_⟩
  intro θ hθ
  obtain ⟨ε,hε,hb⟩ := hs θ hθ
  refine ⟨ε,hε,?_⟩
  intro l hl
  obtain ⟨b,u,hd,hp,hm,hj,hk⟩ := hb l hl
  have he (t : ℝ) (ht : t ∈ Ioo 0 l) : F.F (t • (θ:Space 8)) = f.F (t • (θ:Space 8)) := by
    apply hf.agrees
    have ha' := f.star _ hd.1 (t/l) ⟨(div_pos ht.1 hl.1).le,(div_le_one hl.1).mpr ht.2.le⟩
    rwa [smul_smul,div_mul_cancel₀ _ hl.1.ne'] at ha'
  let B : Columns I8 (fun t => F.F (t • (θ:Space 8))) l :=
    ⟨b.length,b.J,b.V,b.W,b.Z,b.K,b.dJ,b.dV,b.dW,b.cZ,b.cK,b.zero,b.speed,
      fun t ht => by rw [he t ht]; exact b.inside t ht,
      fun t ht => by rw [he t ht]; exact b.family t ht⟩
  exact ⟨B,u,by rw [hf.shortest]; exact hf.contains hd.1,hp,hm,hj,hk⟩

end BoundaryArea.Eight
end
end

/-! ## RegularGeo -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在内点邻域中的测地线可局部比较。速度始终取坐标曲线本身的导数。 -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

def RegularGeo (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] (γ : ℝ → M) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ γ t ∈ I.interior M ∧
    ∀ q : M, γ t ∈ (extChartAt I q).source →
      ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (extChartAt I q ∘ γ)
        (deriv (extChartAt I q ∘ γ)) s

theorem RegularGeo.congr (h : RegularGeo I γ t) (he : η =ᶠ[𝓝 t] γ) : RegularGeo I η t := by
  refine ⟨h.1.congr he.symm,by rw [he.eq_of_nhds]; exact h.2.1,?_⟩
  intro q hq
  rw [he.eq_of_nhds] at hq
  have ha := he.fun_comp (extChartAt I q)
  have hb : deriv (extChartAt I q ∘ η) =ᶠ[𝓝 t] deriv (extChartAt I q ∘ γ) :=
    ha.deriv
  filter_upwards [h.2.2 q hq,eventually_eventually_nhds.mpr ha,
    eventually_eventually_nhds.mpr hb] with s hs ha' hb'
  exact hs.transfer ha' hb'

theorem regular_local {V : ∀ s, TangentSpace I (γ s)}
    (h : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ I.interior M ∧ InCharts I γ V s) :
    RegularGeo I γ t := by
  refine ⟨h.self_of_nhds.1,h.self_of_nhds.2.1,?_⟩
  intro q hq
  let W := fun s => (trivAt I q).continuousLinearMapAt ℝ (γ s) (V s)
  have hh : ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (extChartAt I q ∘ γ) W s := by
    filter_upwards [h,h.self_of_nhds.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)]
      with s hs hu
    exact hs.2.2 q hu
  have he : deriv (extChartAt I q ∘ γ) =ᶠ[𝓝 t] W := hh.mono fun _ hs => hs.1.deriv
  filter_upwards [hh,eventually_eventually_nhds.mpr he] with s hs hd
  exact hs.transfer EventuallyEq.rfl hd


end BoundaryArea.LC
end
end

/-! ## GeoUnique -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem RegularGeo.unique (h : RegularGeo I γ t) (k : RegularGeo I η t)
    (he : γ =ᶠ[𝓝[≤] t] η) : γ =ᶠ[𝓝 t] η := by
  let p := γ t
  let φ := extChartAt I p
  have hx : γ t = η t := he.eq_of_nhdsWithin (by simp)
  have ha : γ t ∈ φ.source := mem_extChartAt_source _
  have hb : η t ∈ φ.source := by rw [← hx]; exact ha
  have hg := h.2.2 p ha
  have hk := k.2.2 p hb
  have h₁ := left_speed (he.fun_comp φ) hg.self_of_nhds.1 hk.self_of_nhds.1
  have h₂ := chart_ivp (t:=t) (c:=φ ∘ γ) (a:=φ ∘ η) (interiorMetric I h.2.1) hg hk (congrArg φ hx) h₁
  filter_upwards [h₂,h.1.preimage_mem_nhds (extChartAt_source_mem_nhds' ha),
    k.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hb)] with s hs hp hq
  exact φ.injOn hp hq hs

end BoundaryArea.LC
end
end

/-! ## Arc -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从固定初段出发的内点测地线延拓。终点可以仍在局部解的开区间中。 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {ι : Type*} {S : ι → ℝ → M} {z : ι}

structure Arc (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    {ι : Type*} (S : ι → ℝ → M) (z : ι) (γ : ℝ → M) (a : ℝ) : Prop where
  pos : 0 < a
  start : γ =ᶠ[𝓝[≥] (0:ℝ)] S z
  cont : ContinuousOn γ (Icc 0 a)
  smooth : ∀ t ∈ Ioc 0 a, RegularGeo I γ t

theorem Arc.extend (h : Arc I S z γ a) (hab : a ≤ b) (he : γ =ᶠ[𝓝 a] η)
    (hr : ∀ t ∈ Icc a b, RegularGeo I η t) :
    ∃ σ, Arc I S z σ b ∧ ∀ t ∈ Icc a b, σ =ᶠ[𝓝 t] η := by
  let σ := fun s => if s < a then γ s else η s
  have hl {t : ℝ} (ht : t < a) : σ =ᶠ[𝓝 t] γ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact if_pos hs
  have hu {t : ℝ} (ht : a ≤ t) : σ =ᶠ[𝓝 t] η := by
    rcases ht.eq_or_lt with e|e
    · subst t
      filter_upwards [he] with s hs
      simp only [σ,hs,ite_self]
    filter_upwards [Ioi_mem_nhds e] with s hs
    exact if_neg (not_lt.mpr (le_of_lt hs))
  refine ⟨σ,⟨h.pos.trans_le hab,((hl h.pos).filter_mono nhdsWithin_le_nhds).trans h.start,?_,?_⟩,
    fun _ ht => hu ht.1⟩
  · intro s hs
    rcases lt_or_ge s a with e|e
    · have hh : ContinuousWithinAt γ (Icc 0 b) s :=
        (h.cont s ⟨hs.1,e.le⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e)]
            with u h₁ h₂
          exact ⟨h₁.1,le_of_lt h₂⟩)
      exact hh.congr_of_eventuallyEq ((hl e).filter_mono nhdsWithin_le_nhds) (hl e).eq_of_nhds
    · exact ((hr _ ⟨e,hs.2⟩).1.congr (hu e).symm).continuousWithinAt
  · intro s hs
    rcases lt_or_ge s a with e|e
    · exact (h.smooth _ ⟨hs.1,e.le⟩).congr (hl e)
    · exact (hr _ ⟨e,hs.2⟩).congr (hu e)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Arc.match_on (h : Arc I S z γ a) (hd : ContinuousOn η (Icc 0 a))
    (he : η =ᶠ[𝓝[≥] (0:ℝ)] S z) (hr : ∀ t ∈ Ioo 0 a, RegularGeo I η t) :
    EqOn γ η (Icc 0 a) :=
  propagate_eq h.cont hd (h.start.trans he.symm)
    (fun s hs => (h.smooth s (Ioo_subset_Ioc_self hs)).unique (hr s hs))

theorem Arc.unique (h : Arc I S z γ a) (k : Arc I S z η a) : γ a = η a :=
  h.match_on k.cont k.start (fun s hs => k.smooth s (Ioo_subset_Ioc_self hs))
    (right_mem_Icc.mpr h.pos.le)

end BoundaryArea.LC
end
end

/-! ## GeoRecord -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 用位置、速度这一对坐标记录测地线族的光滑依赖。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}

def recordAt (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (p : M) (γ : ℝ → M) (t : ℝ) : E × E :=
  (extChartAt I p (γ t),deriv (extChartAt I p ∘ γ) t)

def Stage (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (S : E → ℝ → M) (z : E) (t : ℝ) (p : M) : Prop :=
  ∃ P : E → E × E, ContDiffAt ℝ 1 P z ∧ ∀ᶠ w in 𝓝 z,
    ∃ γ, Arc I S w γ t ∧ γ t ∈ (extChartAt I p).source ∧ recordAt I p γ t = P w

theorem RegularGeo.record (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I p).source) :
    ContinuousAt (recordAt I p γ) t :=
  (h.2.2 p hp).self_of_nhds.phase.continuousAt

theorem RegularGeo.change [FiniteDimensional ℝ E] (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I p).source)
    (hq : γ t ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    recordAt I q γ t = (T (recordAt I p γ t).1,
      fderiv ℝ T (recordAt I p γ t).1 (recordAt I p γ t).2) := by
  haveI := FiniteDimensional.complete ℝ E
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have ht : ContDiffAt ℝ 3 T (extChartAt I p (γ t)) :=
    (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp (interior_chart hp h.2.1))
  have he : extChartAt I q ∘ γ =ᶠ[𝓝 t] T ∘ (extChartAt I p ∘ γ) := by
    filter_upwards [h.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with s hs
    simp only [T,Function.comp_apply,(extChartAt I p).left_inv hs]
  have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (h.2.2 p hp).self_of_nhds.1
  exact Prod.ext he.eq_of_nhds (he.deriv_eq.trans hd.deriv)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem Arc.same_record (h : Arc I S z γ t) (k : Arc I S z η t) (p : M) :
    recordAt I p γ t = recordAt I p η t := by
  have he : γ =ᶠ[𝓝[≤] t] η := by
    filter_upwards [Icc_mem_nhdsLE h.pos] with s hs
    exact h.match_on k.cont k.start (fun u hu => k.smooth u (Ioo_subset_Ioc_self hu)) hs
  have hd := (h.smooth _ ⟨h.pos,le_rfl⟩).unique (k.smooth _ ⟨k.pos,le_rfl⟩) he
  exact Prod.ext (congrArg (extChartAt I p) hd.eq_of_nhds) (hd.fun_comp (extChartAt I p)).deriv_eq

end BoundaryArea.LC
end
end

/-! ## GeoStage -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在接点附近更换坐标图时保持初值的联合正则性。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


theorem Stage.obtain_data (h : Stage I S z t p) (ha : Arc I S z γ t) :
    ∃ P : E → E × E, ContDiffAt ℝ 1 P z ∧ γ t ∈ (extChartAt I p).source ∧
      recordAt I p γ t = P z ∧ ∀ᶠ w in 𝓝 z,
        ∃ η, Arc I S w η t ∧ η t ∈ (extChartAt I p).source ∧ recordAt I p η t = P w := by
  obtain ⟨P,hP,hg⟩ := h
  obtain ⟨η,k,hq,he⟩ := hg.self_of_nhds
  exact ⟨P,hP,by rw [ha.unique k]; exact hq,(ha.same_record k p).trans he,hg⟩

theorem Stage.switch (h : Stage I S z t p) (ha : Arc I S z γ t)
    (hq : γ t ∈ (extChartAt I q).source) : Stage I S z t q := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨P,hP,hp,he,hg⟩ := h.obtain_data ha
  let φ := extChartAt I p
  let T := extChartAt I q ∘ φ.symm
  have hi := (ha.smooth _ ⟨ha.pos,le_rfl⟩).2.1
  have ht : ContDiffAt ℝ 3 T (P z).1 := by
    rw [← he]
    exact (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp (interior_chart hp hi))
  have hn : ∀ᶠ y in 𝓝 (P z).1, y ∈ φ.target → φ.symm y ∈ (extChartAt I q).source := by
    rw [← he]
    have hu : ContinuousWithinAt φ.symm φ.target (φ (γ t)) :=
      continuousOn_extChartAt_symm p _ (φ.map_source hp)
    apply eventually_nhdsWithin_iff.mp
    apply hu.preimage_mem_nhdsWithin
    rw [φ.left_inv hp]
    exact extChartAt_source_mem_nhds' hq
  refine ⟨fun w => (T (P w).1,fderiv ℝ T (P w).1 (P w).2),?_,?_⟩
  · exact ((ht.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)).comp z hP.fst).prodMk
      (((ht.fderiv_right (show (1:WithTop ℕ∞)+1 ≤ 3 by norm_num)).comp z hP.fst).clm_apply hP.snd)
  filter_upwards [hg,hP.fst.continuousAt.eventually hn] with w hw hw'
  obtain ⟨η,hη,hu,hv⟩ := hw
  have hk : η t ∈ (extChartAt I q).source := by
    rw [← hv] at hw'
    have hh : φ.symm (φ (η t)) ∈ (extChartAt I q).source := hw' (φ.map_source hu)
    rwa [φ.left_inv hu] at hh
  refine ⟨η,hη,hk,?_⟩
  rw [← hv]
  exact (hη.smooth _ ⟨hη.pos,le_rfl⟩).change hu hk

end BoundaryArea.LC
end
end

/-! ## GeoLift -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在图像内部把延拓度量的坐标解还原为流形测地线。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


variable {g : E → Form E} {x v : ℝ → E}

omit [RiemannianBundle (fun y : M => TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem chart_open_at (hp : p ∈ (extChartAt I q).source) (hi : p ∈ I.interior M) :
    extChartAt I q p ∈ interior (extChartAt I q).target := by
  haveI := FiniteDimensional.complete ℝ E
  apply mem_interior_iff_mem_nhds.mpr
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (interior_chart hp hi))]
  exact extChartAt_target_mem_nhdsWithin_of_mem ((extChartAt I q).map_source hp)

theorem lift_solution (he : EqOn g (metricIn I q) (range I))
    (hh : ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s)
    (ht : x t ∈ interior (extChartAt I q).target) :
    let η := (extChartAt I q).symm ∘ x
    RegularGeo I η t ∧ η t ∈ (extChartAt I q).source ∧ recordAt I q η t = (x t,v t) := by
  let φ := extChartAt I q
  let η := φ.symm ∘ x
  have hx := hh.self_of_nhds.2.1
  have hn := hx.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ht)
  have hd : φ ∘ η =ᶠ[𝓝 t] x := by
    filter_upwards [hn] with s hs
    exact φ.right_inv (interior_subset hs)
  refine ⟨regular_local (V:=fun s => liftAt I q (η s) (v s)) ?_,
    φ.map_target (interior_subset ht),Prod.ext hd.eq_of_nhds (hd.deriv_eq.trans hx.deriv)⟩
  filter_upwards [hn,hh] with s hs hg
  have h₁ : x s ∈ φ.target := interior_subset hs
  have h₂ : x s ∈ interior (range I) :=
    interior_mono (extChartAt_target_subset_range q) hs
  have hi : η s ∈ I.interior M := by
    apply chart_interior (φ.map_target h₁)
    rw [φ.right_inv h₁]
    exact h₂
  have hc : ContinuousAt φ.symm (x s) :=
    (continuousOn_extChartAt_symm q _ h₁).continuousAt (mem_interior_iff_mem_nhds.mp hs)
  refine ⟨hc.comp hg.2.1.continuousAt,hi,geodesic_in_charts h₁ hi ⟨hg.2.1,?_⟩⟩
  have hu := gamma_extension he I.uniqueDiffOn (interior_subset h₂) hg.1
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp h₂)] at hu
  rw [hu]
  exact hg.2.2

end BoundaryArea.LC
end
end

/-! ## GeoSplice -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 连接任意坐标初值解与已有的内点弧。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


variable {g : E → Form E} {x v : ℝ → E}

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem RegularGeo.extended (h : RegularGeo I γ t)
    (hp : γ t ∈ (extChartAt I q).source) (he : EqOn g (metricIn I q) (range I))
    (hg : MetricAt g (extChartAt I q (γ t))) :
    ∀ᶠ s in 𝓝 t, GeodesicAt g (extChartAt I q ∘ γ) (deriv (extChartAt I q ∘ γ)) s := by
  haveI := FiniteDimensional.complete ℝ E
  have hh := h.2.2 q hp
  have hu := hh.self_of_nhds.1.continuousAt
  filter_upwards [hh,hu.eventually hg.eventually,hu.preimage_mem_nhds
    (isOpen_interior.mem_nhds (interior_chart hp h.2.1))] with s hs hm hi
  have hk := gamma_extension he I.uniqueDiffOn (interior_subset hi) hm
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hi)] at hk
  refine ⟨hs.1,?_⟩
  rw [← hk]
  exact hs.2

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem RegularGeo.match_chart (h : RegularGeo I γ t) (hp : γ t ∈ (extChartAt I q).source)
    (he : EqOn g (metricIn I q) (range I)) (hi : recordAt I q γ t = (x t,v t))
    (hh : ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s) :
    extChartAt I q ∘ γ =ᶠ[𝓝 t] x := by
  have hx : extChartAt I q (γ t) = x t := congrArg Prod.fst hi
  have hg : MetricAt g (extChartAt I q (γ t)) := hx.symm ▸ hh.self_of_nhds.1
  exact chart_ivp (c:=extChartAt I q ∘ γ) (t:=t) hg (h.extended hp he hg)
    (hh.mono fun _ hs => hs.2) hx (congrArg Prod.snd hi)

theorem Arc.splice (h : Arc I S z γ a) (hp : γ a ∈ (extChartAt I q).source)
    (he : EqOn g (metricIn I q) (range I)) (hi : recordAt I q γ a = (x a,v a))
    (hab : a ≤ b)
    (hh : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s)
    (ht : ∀ t ∈ Icc a b, x t ∈ interior (extChartAt I q).target) :
    ∃ η, Arc I S z η b ∧ η b ∈ (extChartAt I q).source ∧ recordAt I q η b = (x b,v b) := by
  let φ := extChartAt I q
  have ha := h.smooth _ ⟨h.pos,le_rfl⟩
  have hx := ha.match_chart hp he hi (hh a (left_mem_Icc.mpr hab))
  have hk : γ =ᶠ[𝓝 a] φ.symm ∘ x := by
    filter_upwards [hx,ha.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with s hs hu
    exact (φ.left_inv hu).symm.trans (congrArg φ.symm hs)
  obtain ⟨η,k,hn⟩ := h.extend hab hk (fun s hs => (lift_solution he (hh s hs) (ht s hs)).1)
  have hb := right_mem_Icc.mpr hab
  have hu := hn b hb
  have hd := (lift_solution he (hh b hb) (ht b hb)).2
  refine ⟨η,k,by rw [hu.eq_of_nhds]; exact hd.1,Eq.trans ?_ hd.2⟩
  exact Prod.ext (congrArg φ hu.eq_of_nhds) (hu.fun_comp φ).deriv_eq

end BoundaryArea.LC
end
end

/-! ## GeoWindow -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在统一时间窗中重新启动初值问题，输出对初始参数和时间联合可微的解。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


def SolvesWindow (g : E → Form E) (U : Set E) (Y : E × ℝ → E × E)
    (w : E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContDiffAt ℝ 1 Y (w,t) ∧ (Y (w,t)).1 ∈ U ∧
    ∀ᶠ s in 𝓝 t, MetricAt g (Y (w,s)).1 ∧
      GeodesicAt g (fun r => (Y (w,r)).1) (fun r => (Y (w,r)).2) s

theorem restart_window {g : E → Form E} {X : E × E} {U : Set E}
    (hg : MetricAt g X.1) (hu : U ∈ 𝓝 X.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ≤ b → b-a < δ →
      ∀ P : E → E × E, ContDiffAt ℝ 1 P z → dist (P z) X < δ →
      ∃ Y : E × ℝ → E × E, ∀ᶠ w in 𝓝 z, Y (w,a) = P w ∧ SolvesWindow g U Y w a b := by
  obtain ⟨Φ,hΦ⟩ := hg.flow_one X.2
  have h₀ : Φ (X,0) = X := hΦ.self_of_nhds.2.1
  have hc : Tendsto (fun y => (Φ y).1) (𝓝 (X,0)) (𝓝 X.1) := by
    simpa only [h₀] using (show ContinuousAt Φ (X,0) from hΦ.self_of_nhds.1.continuousAt).fst.tendsto
  have h : ∀ᶠ y in 𝓝 (X,(0:ℝ)), (ContDiffAt ℝ 1 Φ y ∧ Runs g Φ y) ∧
      (Φ y).1 ∈ U ∧ MetricAt g (Φ y).1 :=
    hΦ.and ((hc.eventually (eventually_mem_set.mpr hu)).and (hc.eventually hg.eventually))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ,hδ,?_⟩
  intro a b hab hδ' P hP hd
  let T := fun y : E × ℝ => (P y.1,y.2-a)
  refine ⟨Φ ∘ T,?_⟩
  filter_upwards [hP.eventually (by simp),hP.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show P z ∈ ball X δ from hd))] with w hw hw'
  have ht (s : ℝ) (hs : |s-a| < δ) : T (w,s) ∈ ball (X,(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hw',by simpa only [T,Real.dist_eq,sub_zero] using hs⟩
  refine ⟨?_,?_⟩
  · have hk := (hb _ (ht a (by simpa using hδ))).1.2.1
    simpa only [Function.comp_apply,T,sub_self] using hk
  intro t ht'
  have hta : |t-a| < δ := by rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]; linarith [ht'.2]
  have hk := hb _ (ht t hta)
  have hT : ContDiffAt ℝ 1 T (w,t) :=
    (hw.comp _ contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  refine ⟨hk.1.1.comp _ hT,hk.2.1,?_⟩
  filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually
    (gt_mem_nhds hta)] with s hs
  have hl := hb _ (ht s hs)
  exact ⟨hl.2.2,GeodesicAt.move (s:=s) (u:=a)
    (c:=fun u => (Φ (P w,u)).1) (v:=fun u => (Φ (P w,u)).2) hl.1.2.2⟩

end BoundaryArea.LC
end
end

/-! ## GeoAdvance -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在任意内点的一个统一时间区间上推进测地线族。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


theorem stage_advance (hγ : ∀ᶠ s in 𝓝 t, Arc I S z γ s) :
    ∀ᶠ a in 𝓝[<] t, (∃ p, Stage I S z a p) → ∀ᶠ b in 𝓝 t, ∃ p, Stage I S z b p := by
  let q := γ t
  let φ := extChartAt I q
  have hm : γ t ∈ φ.source := mem_extChartAt_source q
  have h := hγ.self_of_nhds
  have hr := h.smooth _ ⟨h.pos,le_rfl⟩
  let X := recordAt I q γ t
  have hg : MetricAt (metricIn I q) X.1 := interiorMetric I hr.2.1
  obtain ⟨δ,hδ,hb⟩ := restart_window (z:=z) hg
    (isOpen_interior.mem_nhds (chart_open_at hm hr.2.1))
  have hd : ∀ᶠ a in 𝓝 t, dist (recordAt I q γ a) X < δ :=
    (hr.record hm).preimage_mem_nhds (ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show t-δ < t by linarith)),hγ.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds
      (hr.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hm))] with a ha ht h₁ h₂ h₃
  rintro ⟨p,hp⟩
  obtain ⟨P,hP,_,he,hw⟩ := (hp.switch h₁ h₃).obtain_data h₁
  rw [he] at h₂
  filter_upwards [Ioi_mem_nhds (show a < t from ha),
    Iio_mem_nhds (show t < a+δ by linarith [show t-δ < a from ht])] with b hab hba
  have hab' := (show a < b from hab).le
  obtain ⟨Y,hY⟩ := hb a b hab' (by linarith [show b < a+δ from hba]) P hP h₂
  have hf := (hY.self_of_nhds.2 b (right_mem_Icc.mpr hab')).1
  refine ⟨q,fun w => Y (w,b),hf.comp z (contDiffAt_id.prodMk contDiffAt_const),?_⟩
  filter_upwards [hw,hY] with w h₄ h₅
  obtain ⟨η,hη,hq,hk⟩ := h₄
  exact hη.splice (x:=fun s => (Y (w,s)).1) (v:=fun s => (Y (w,s)).2) hq
    (fun _ _ => rfl) (hk.trans h₅.1.symm) hab'
    (fun s hs => (h₅.2 s hs).2.2) (fun s hs => (h₅.2 s hs).2.1)

theorem interval_induction {P : ℝ → Prop} (h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), P s)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ a in 𝓝[<] t, P a → ∀ᶠ b in 𝓝 t, P b) :
    ∀ t ∈ Ioo (0:ℝ) 1, P t := by
  intro b hb
  by_contra h
  let B := {s | s ∈ Ioo (0:ℝ) 1 ∧ ¬ P s}
  have hn : B.Nonempty := ⟨b,hb,h⟩
  obtain ⟨r,hr,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  have hl : r ∈ lowerBounds B := by
    intro y hy
    exact le_of_not_gt (fun hh => hy.2 (hP ⟨hy.1.1,hh⟩))
  let t := sInf B
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨hr.trans_le (le_csInf hn hl),(csInf_le ⟨r,hl⟩ (show b ∈ B from ⟨hb,h⟩)).trans_lt hb.2⟩
  obtain ⟨a,ha,ha'⟩ := ((hs t ht).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1))).exists
  have hpa : P a := by
    by_contra hx
    exact ha'.2.not_ge (csInf_le ⟨r,hl⟩ (show a ∈ B from ⟨⟨ha'.1,ha'.2.trans ht.2⟩,hx⟩))
  have hc : t ∈ closure B := csInf_mem_closure hn ⟨r,hl⟩
  obtain ⟨u,hu,hb'⟩ := (mem_closure_iff_nhds.mp hc) _ (ha hpa)
  exact hb'.2 hu

end BoundaryArea.LC
end
end

/-! ## GeoTrace -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 最短曲线在开段满足测地线方程，末端仅要求连续。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


structure ToWall (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (S : E → ℝ → M) (z : E) (γ : ℝ → M) : Prop where
  start : γ =ᶠ[𝓝[≥] (0:ℝ)] S z
  cont : ContinuousOn γ (Icc 0 1)
  reg : ∀ s ∈ Ioo 0 1, RegularGeo I γ s

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem ToWall.arc (h : ToWall I S z γ) (ht : t ∈ Ioo 0 1) : Arc I S z γ t :=
  ⟨ht.1,h.start,h.cont.mono (Icc_subset_Icc_right ht.2.le),fun _ hs =>
    h.reg _ ⟨hs.1,hs.2.trans_lt ht.2⟩⟩

theorem ToWall.advance (h : ToWall I S z γ)
    (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ p, Stage I S z t p) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ p, Stage I S z t p :=
  interval_induction h₀ fun _ ht => stage_advance
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono (fun _ hs => h.arc hs))

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem RegularGeo.retime {u : ℝ} (h : RegularGeo I γ (t*u)) :
    RegularGeo I (fun s => γ (s*u)) t := by
  have hc : ContinuousAt (fun r => r*u) t := continuousAt_id.mul continuousAt_const
  refine ⟨h.1.comp (f:=fun r => r*u) hc,h.2.1,?_⟩
  intro q hq
  let φ := extChartAt I q
  let V := fun r => u • deriv (φ ∘ γ) (r*u)
  have hh : ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (fun r => φ (γ (r*u))) V s :=
    (hc.eventually (h.2.2 q hq)).mono fun s hs => hs.scale
  have he : deriv (fun r => φ (γ (r*u))) =ᶠ[𝓝 t] V := hh.mono fun _ hs => hs.1.deriv
  filter_upwards [hh,eventually_eventually_nhds.mpr he] with s hs hd
  exact hs.transfer EventuallyEq.rfl hd

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem normalize_segment {l : ℝ} (hl : 0 < l)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist (γ a) (γ b) = |a-b| * l) :
    UnitSegment (fun s => γ (s/l)) l := by
  have hm {s : ℝ} (hs : s ∈ Icc 0 l) : s/l ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hl.le,(div_le_one hl).mpr hs.2⟩
  intro s hs t ht
  rw [hd _ (hm hs) _ (hm ht),← sub_div,abs_div,abs_of_pos hl,div_mul_cancel₀ _ hl.ne']

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem shortest_regular [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun y : M => TangentSpace I y)]
    {l : ℝ} (hl : 0 < l) (hu : UnitSegment (fun s => γ (s/l)) l)
    (hi : MapsTo γ (Ioo 0 1) (I.interior M)) (ht : t ∈ Ioo 0 1) :
    RegularGeo I γ t := by
  let σ := fun s => γ (s/l)
  have hm : MapsTo σ (Ioo 0 l) (I.interior M) :=
    fun _ hs => hi ⟨div_pos hs.1 hl,(div_lt_one hl).mpr hs.2⟩
  have hs : t*l ∈ Ioo 0 l := ⟨mul_pos ht.1 hl,by nlinarith [ht.2]⟩
  have hh : RegularGeo I σ (t*l) := by
    apply regular_local (V:=fun s => mfderiv 𝓘(ℝ) I σ s 1)
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s hs'
    have hk := segment_geodesic hu hs' hm
    exact ⟨hk.2.1.continuousAt,hm hs',hk.1⟩
  simpa only [σ,mul_div_cancel_right₀ _ hl.ne'] using hh.retime (u:=l) (t:=t)

end BoundaryArea.LC
end
end

/-! ## EndpointPatches -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 沿同一最短射线重新标定时间，短射线内部给出全邻域的初始数据。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance seedTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

def beam {M : Type*} [MetricSpace M] {p : M} (F : Flow E p) (z : E) (s : ℝ) := F.F (s • z)

def Seed (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M] {p : M}
    (F : Flow E p) (B : E → E) : Prop :=
  ContDiffAt ℝ 2 B 0 ∧ ∀ᶠ w in 𝓝[F.D] (0:E), F.F w ∈ (extChartAt I p).source ∧
    extChartAt I p (F.F w) = B w ∧ (F.F w ∈ I.interior M → F.D ∈ 𝓝 w)

theorem beam_trace (hs : ShortCharts (I.interior M)) (hz : z ∈ F.D) (hn : z ≠ 0) :
    ToWall I (beam F) z (beam F z) := by
  have hu := normalize_segment (γ:=beam F z) (norm_pos_iff.mpr hn)
    (fun _ h _ k => F.straight hz h k)
  exact ⟨EventuallyEq.rfl,F.cont.comp (continuous_id.smul continuous_const).continuousOn
    (F.star z hz.1),fun _ ht => shortest_regular (norm_pos_iff.mpr hn) hu
      (fun _ h => F.before hs z hz hn _ h) ht⟩

theorem beam_arc (hs : ShortCharts (I.interior M)) (ha : 0 < a) (hat : t < a)
    (ht : 0 < t) (hz : a • z ∈ F.D) (hn : z ≠ 0) :
    Arc I (beam F) z (beam F z) t := by
  have h := beam_trace hs hz (smul_ne_zero ha.ne' hn)
  have he : (fun s : ℝ => beam F (a • z) (s*a⁻¹)) = beam F z := by
    funext s
    simp only [beam,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  refine ⟨ht,EventuallyEq.rfl,?_,?_⟩
  · rw [← he]
    exact h.cont.comp (continuous_id.mul continuous_const).continuousOn (fun s hu => by
      rw [← div_eq_mul_inv]
      exact ⟨div_nonneg hu.1 ha.le,(div_le_one ha).mpr (hu.2.trans hat.le)⟩)
  intro s hu
  have hl : s*a⁻¹ ∈ Ioo (0:ℝ) 1 := by
    rw [← div_eq_mul_inv]
    exact ⟨div_pos hu.1 ha,(div_lt_one ha).mpr (hu.2.trans_lt hat)⟩
  rw [← he]
  exact (h.reg _ hl).retime

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E] in
theorem Seed.at_short {B : E → E} (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hz : z ∈ F.D) (hn : z ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiffAt ℝ 2 B (t • z) ∧
      ∀ᶠ w in 𝓝 (t • z), w ∈ F.D ∧ F.F w ∈ (extChartAt I p).source ∧
        extChartAt I p (F.F w) = B w := by
  have hl : Tendsto (fun t : ℝ => t • z) (𝓝[>] (0:ℝ)) (𝓝 (0:E)) := by
    simpa using (continuous_id.smul (continuous_const (y:=z))).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  have hx := eventually_nhdsWithin_iff.mp h.2
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,hl.eventually (h.1.eventually (by simp)),
    hl.eventually (eventually_eventually_nhds.mpr hx)] with t ht hd he
  have ht' := F.star_D hz (Ioo_subset_Icc_self ht)
  refine ⟨hd,?_⟩
  filter_upwards [(he.self_of_nhds ht').2.2 (F.before hs z hz hn t ht),he] with w hw hw'
  exact ⟨hw,(hw' hw).1,(hw' hw).2.1⟩

end BoundaryArea.LC
end

/-! 由极点附近的二阶正规坐标启动族的延拓。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance launchTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem Seed.launch {B : E → E} (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hz : z ∈ F.D) (hn : z ≠ 0) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ q, Stage I (beam F) z t q := by
  apply (beam_trace hs hz hn).advance
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.at_short hs hz hn)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  obtain ⟨a,hat,har⟩ := exists_between ht.2
  have ha := ht.1.trans hat
  obtain ⟨hd,hw⟩ := hh ht
  have hwa := (hh (show a ∈ Ioo (0:ℝ) r from ⟨ha,har⟩)).2
  let P := fun w : E => (B (t • w), fderiv ℝ B (t • w) w)
  have hs' : ContDiffAt ℝ 1 (fun w : E => t • w) z := contDiffAt_const.smul contDiffAt_id
  have hp : ContDiffAt ℝ 1 P z :=
    ((hd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp _ hs').prodMk
    (((hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp _ hs').clm_apply contDiffAt_id)
  refine ⟨p,P,hp,?_⟩
  filter_upwards [(continuous_const.smul continuous_id : Continuous (fun w : E => a • w)).continuousAt.eventually hwa,
    hs'.continuousAt.eventually (eventually_eventually_nhds.mpr hw),
    hs'.continuousAt.eventually (hd.eventually (by simp)),(continuousAt_id (x:=z)).eventually_ne hn]
      with w h₁ h₂ h₃ h₄
  have he : extChartAt I p ∘ beam F w =ᶠ[𝓝 t] (fun s => B (s • w)) :=
    ((continuous_id.smul (continuous_const (y:=w))).continuousAt.eventually h₂).mono
      fun _ hu => hu.2.2
  refine ⟨beam F w,beam_arc hs ha hat ht.1 h₁.1 h₄,h₂.self_of_nhds.2.1,
    Prod.ext he.eq_of_nhds (he.deriv_eq.trans ?_)⟩
  exact (radial_deriv (v:=w) (t:=t) (h₃.differentiableAt (by norm_num))).deriv

end BoundaryArea.LC
end

/-! 把坐标解与真实最短弧的相等关系由内点推进到末端。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


variable {g : E → Form E} {x v : ℝ → E}

theorem ToWall.follow (h : ToWall I S z γ) (ha : a ∈ Ioo (0:ℝ) 1)
    (he : EqOn g (metricIn I q) (range I)) (hk : Arc I S z η a)
    (hi : recordAt I q η a = (x a,v a))
    (hp : ∀ t ∈ Icc a 1, γ t ∈ (extChartAt I q).source)
    (hh : ∀ t ∈ Icc a 1, ∀ᶠ s in 𝓝 t, MetricAt g (x s) ∧ GeodesicAt g x v s) :
    EqOn (extChartAt I q ∘ γ) x (Icc a 1) := by
  have hu := left_mem_Icc.mpr ha.2.le
  have hc := (continuousOn_extChartAt (I:=I) q).comp
    (h.cont.mono (Icc_subset_Icc_left ha.1.le)) hp
  have hd : ContinuousOn x (Icc a 1) :=
    fun s hs => (hh s hs).self_of_nhds.2.1.continuousAt.continuousWithinAt
  have hm := (h.reg a ha).match_chart (hp a hu) he
    (((h.arc ha).same_record hk q).trans hi) (hh a hu)
  apply propagate_eq hc hd (hm.filter_mono nhdsWithin_le_nhds)
  intro t ht hl
  have ht' := Ioo_subset_Icc_self ht
  have hr := h.reg t ⟨ha.1.trans ht.1,ht.2⟩
  have hv := left_speed hl (hr.2.2 q (hp t ht')).self_of_nhds.1
    (hh t ht').self_of_nhds.2.1
  exact hr.match_chart (hp t ht') he
    (Prod.ext (hl.eq_of_nhdsWithin (by simp)) hv) (hh t ht')

end BoundaryArea.LC
end

/-! 在末端附近对全部相邻的最短向量选同一张图。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance beamChartTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
  [FiniteDimensional ℝ E] in
theorem beam_chart (hz : z ∈ F.D) (hq : F.F z ∈ (extChartAt I q).source) :
    ∀ᶠ a in 𝓝[<] (1:ℝ), ∀ᶠ w in 𝓝[F.D] z, ∀ t ∈ Icc a 1,
      beam F w t ∈ (extChartAt I q).source := by
  have hc := eventually_nhdsWithin_iff.mp
    ((F.cont z hz.1).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq))
  have ht : Tendsto (fun y : E × ℝ => y.2 • y.1) (𝓝 (z,1)) (𝓝 z) := by
    simpa using (continuous_snd.smul continuous_fst : Continuous (fun y : E × ℝ => y.2 • y.1)).tendsto (z,1)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually hc)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    Ioo_mem_nhdsLT (show 1-δ < 1 by linarith)] with a ha ha'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)] with w hw hw'
  intro s hs
  have hm : (w,s) ∈ ball (z,(1:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hw',?_⟩
    simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith [ha'.1,hs.1]
  exact hd _ hm (F.star w hw.1 s ⟨ha.1.le.trans hs.1,hs.2⟩)

end BoundaryArea.LC
end

/-! 末端坐标解的存在性与邻近最短向量在同一张图内的控制。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance lastWindowTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {g : E → Form E} {v : E} {B : E → E}

theorem last_window (hs : ShortCharts (I.interior M)) (h : Seed I F B)
    (hz : z ∈ F.D) (hn : z ≠ 0) (hq : F.F z ∈ (extChartAt I q).source)
    (hg : MetricAt g (extChartAt I q (F.F z)))
    (hl : Tendsto (recordAt I q (beam F z)) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I q (F.F z),v))) :
    ∃ a ∈ Ioo (0:ℝ) 1, ∃ Y : E × ℝ → E × E, ∀ᶠ w in 𝓝 z,
      (∃ η, Arc I (beam F) w η a ∧ η a ∈ (extChartAt I q).source ∧ recordAt I q η a = Y (w,a)) ∧
      SolvesWindow g univ Y w a 1 ∧
      (w ∈ F.D → ∀ t ∈ Icc a 1, beam F w t ∈ (extChartAt I q).source) := by
  let X := (extChartAt I q (F.F z),v)
  obtain ⟨δ,hδ,hd⟩ := restart_window (X:=X) (z:=z) hg univ_mem
  obtain ⟨a,ha,ha',ha'',hsrc⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show 1-δ < 1 by linarith))).and
      ((hl.eventually (eventually_mem_set.mpr (ball_mem_nhds X hδ))).and
        (beam_chart hz hq)))).exists
  obtain ⟨p,hp⟩ := h.launch hs hz hn a ha
  have hγ := (beam_trace hs hz hn).arc ha
  have hq' := mem_of_mem_nhdsWithin hz hsrc a (left_mem_Icc.mpr ha.2.le)
  obtain ⟨P,hP,_,he,hη⟩ := (hp.switch hγ hq').obtain_data hγ
  obtain ⟨Y,hY⟩ := hd a 1 ha.2.le (by linarith [ha'.1]) P hP (by rw [← he]; exact ha'')
  refine ⟨a,ha,Y,?_⟩
  filter_upwards [hη,hY,eventually_nhdsWithin_iff.mp hsrc] with w h₁ h₂ h₃
  obtain ⟨η,k,hq'',hey⟩ := h₁
  exact ⟨⟨η,k,hq'',hey.trans h₂.1.symm⟩,h₂.2,h₃⟩

end BoundaryArea.LC
end

/-! 在最短域外也保留可延拓的内点弧，从而得到真正的开邻域微分。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance expDefTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

open Classical in
def continued (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    {p : M} (F : Flow E p) (w : E) : M :=
  if h : w ≠ 0 ∧ ∃ η, Arc I (beam F) w η 1 then h.2.choose 1 else F.F w

omit [IsRiemannianManifold I M] in
theorem continued_arc (hn : z ≠ 0) (h : Arc I (beam F) z γ 1) :
    continued I F z = γ 1 := by
  have he : z ≠ 0 ∧ ∃ η, Arc I (beam F) z η 1 := ⟨hn,γ,h⟩
  rw [continued,dif_pos he]
  exact he.2.choose_spec.unique h

theorem continued_eq (hs : ShortCharts (I.interior M)) (hz : z ∈ F.D) :
    continued I F z = F.F z := by
  unfold continued
  split
  · rename_i h
    have hh := beam_trace hs hz h.1
    have hu := h.2.choose_spec.match_on hh.cont hh.start hh.reg (right_mem_Icc.mpr zero_le_one)
    simpa only [beam,one_smul] using hu
  · rfl

def Matches (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (f : E → M) (q : M) (B : E → E) (w : E) : Prop :=
  f w ∈ (extChartAt I q).source ∧ extChartAt I q (f w) = B w ∧
    (f w ∈ I.interior M → f =ᶠ[𝓝 w] (extChartAt I q).symm ∘ B)

theorem Seed.matches {B : E → E} (h : Seed I F B) (hs : ShortCharts (I.interior M)) :
    ∀ᶠ w in 𝓝[F.D] (0:E), Matches I (continued I F) p B w := by
  filter_upwards [self_mem_nhdsWithin,h.2,mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h.2))] with w hw h₁ h₂
  unfold Matches
  rw [continued_eq hs hw]
  refine ⟨h₁.1,h₁.2.1,?_⟩
  intro hi
  filter_upwards [h₁.2.2 hi,h₂] with y hy h₃
  rw [continued_eq hs hy,Function.comp_apply,← (h₃ hy).2.1,(extChartAt I p).left_inv (h₃ hy).1]

end BoundaryArea.LC
end

/-! 末端局部表示。沿最短域在端点处取值，在内点端点的开邻域上识别真实导数。 -/
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance endDataTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem last_patch {g : E → Form E} {v : E} {B : E → E}
    (hs : ShortCharts (I.interior M)) (h : Seed I F B) (hz : z ∈ F.D) (hn : z ≠ 0)
    (hq : F.F z ∈ (extChartAt I q).source) (he : EqOn g (metricIn I q) (range I))
    (hg : MetricAt g (extChartAt I q (F.F z)))
    (hl : Tendsto (recordAt I q (beam F z)) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I q (F.F z),v))) :
    ∃ A : E → E, ContDiffAt ℝ 1 A z ∧ ∀ᶠ w in 𝓝[F.D] z,
      Matches I (continued I F) q A w := by
  let φ := extChartAt I q
  obtain ⟨a,ha,Y,hY⟩ := last_window hs h hz hn hq hg hl
  let A := fun w : E => (Y (w,1)).1
  have h₁ := right_mem_Icc.mpr ha.2.le
  have hd := (hY.self_of_nhds.2.1 1 h₁).1
  refine ⟨A,(hd.comp z (f:=fun w => (w,(1:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).fst,?_⟩
  have hh := hY.and (eventually_ne_nhds hn)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr hh)] with w hw hnear
  obtain ⟨⟨⟨γ,hγ,_,hrec⟩,hsol,hsrc⟩,hw'⟩ := hnear.self_of_nhds
  have hm := (beam_trace hs hw hw').follow (x:=fun s => (Y (w,s)).1)
    (v:=fun s => (Y (w,s)).2) ha he hγ hrec (hsrc hw) (fun s hs => (hsol s hs).2.2)
  have hp : F.F w ∈ φ.source := by simpa only [beam,one_smul] using hsrc hw 1 h₁
  have hk : φ (F.F w) = A w := by simpa only [Function.comp_apply,beam,one_smul] using hm h₁
  unfold Matches
  rw [continued_eq hs hw]
  refine ⟨hp,hk,?_⟩
  intro hi
  have ht : ∀ᶠ y in 𝓝 w, ∀ s ∈ Icc a 1, (Y (y,s)).1 ∈ interior φ.target := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs'
    have hu : beam F w s ∈ I.interior M := by
      rcases hs'.2.eq_or_lt with e|e
      · simpa only [beam,e,one_smul] using hi
      exact (beam_trace hs hw hw').reg s ⟨ha.1.trans_le hs'.1,e⟩ |>.2.1
    have hv : (Y (w,s)).1 ∈ interior φ.target := by
      have hj : φ (beam F w s) = (Y (w,s)).1 := hm hs'
      rw [← hj]
      exact chart_open_at (hsrc hw s hs') hu
    exact (hsol s hs').1.fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hv)
  filter_upwards [ht,hnear] with y hy hy'
  obtain ⟨⟨⟨η,k,hp',hr⟩,hsol',_⟩,hn'⟩ := hy'
  obtain ⟨σ,hσ,hp'',he'⟩ := k.splice (x:=fun s => (Y (y,s)).1) (v:=fun s => (Y (y,s)).2)
    hp' he hr ha.2.le (fun s hs => (hsol' s hs).2.2) hy
  have hpos : φ (σ 1) = A y := congrArg Prod.fst he'
  exact (continued_arc hn' hσ).trans ((φ.left_inv hp'').symm.trans (congrArg φ.symm hpos))

end BoundaryArea.LC
end

/-! 在终点反向使用正规坐标，不预设边界端点已有切向量。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance reverseTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

theorem reverse_disk (hc : (height8.boundaryForm M).lower 1) (q : M) :
    ∃ (G : Space 8 → Form (Space 8)) (d : NormalDisk G (extChartAt I8 q q)),
      EqOn G (metricIn I8 q) (range I8) ∧ ∃ r : ℝ, 0 < r ∧
        ∀ l ∈ Ioc 0 r, ∀ σ : ℝ → M, UnitSegment σ l → σ 0 = q →
          ∃ w, ∀ s ∈ Icc 0 l, extChartAt I8 q (σ s) = d.e (s • w) := by
  by_cases hi : q ∈ (I8).interior M
  · obtain ⟨d,hd⟩ := center_disk hi
    have hg := (metricIn_order (k:=3) I8 q).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨r,hr,hh⟩ := d.log_segment (fun _ _ => rfl) hg hd
    refine ⟨_,d,fun _ _ => rfl,r,hr,?_⟩
    intro l hl σ hσ hq
    obtain ⟨w,_,hw⟩ := hh l hl σ hq hσ
    exact ⟨w,fun s hs => (hw s hs).2.1⟩
  have hq : q ∈ (I8).boundary M := by rwa [← ModelWithCorners.compl_interior]
  let b : (I8).boundary M := ⟨q,hq⟩
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) b
  have hd' : ContDiffAt ℝ 3 G (extChartAt I8 q q) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨r,hr,hh⟩ := d.start_ray he hd' height8.model (height8.zero_height b)
    (height_bent hc b he hg)
  refine ⟨G,d,he,r,hr,?_⟩
  intro l hl σ hσ h₀
  obtain ⟨w,_,_,hw⟩ := hh l hl σ hσ h₀
  exact ⟨w,fun s hs => (hw s hs).2⟩

theorem end_record (hc : (height8.boundaryForm M).lower 1) (hz : z ∈ F.D) (hn : z ≠ 0) :
    let q := F.F z
    ∃ (G : Space 8 → Form (Space 8)) (v : Space 8),
      EqOn G (metricIn I8 q) (range I8) ∧ MetricAt G (extChartAt I8 q q) ∧
      Tendsto (recordAt I8 q (beam F z)) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I8 q q,v)) := by
  let q := F.F z
  let l := ‖z‖
  have hl : 0 < l := norm_pos_iff.mpr hn
  obtain ⟨G,d,he,r,hr,hh⟩ := reverse_disk hc q
  have hu := normalize_segment (γ:=beam F z) hl (fun _ h _ k => F.straight hz h k)
  have h₀ : beam F z ((l-0)/l) = q := by simp [beam,hl.ne',q]
  obtain ⟨w,hw⟩ := hh (min l r) ⟨lt_min hl hr,min_le_right _ _⟩ _
    (hu.backwards le_rfl (min_le_left l r)) h₀
  let A := fun s : ℝ => (l-s*l) • w
  have ha : A 1 = 0 := by simp [A]
  have hd : ContDiffAt ℝ 2 (d.e ∘ A) 1 := by
    have hk : ContDiffAt ℝ 2 d.e (A 1) := by rw [ha]; exact d.smooth
    exact hk.comp _ (by unfold A; fun_prop)
  have hlimit : Tendsto (fun s => l-s*l) (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using ((continuous_const (y:=l)).sub (continuous_id.mul (continuous_const (y:=l)))).continuousWithinAt
      (s:=Iio (1:ℝ)) (x:=1) |>.tendsto
  have ha' : extChartAt I8 q ∘ beam F z =ᶠ[𝓝[<] (1:ℝ)] d.e ∘ A := by
    filter_upwards [self_mem_nhdsWithin,hlimit.eventually (gt_mem_nhds (lt_min hl hr))] with s hs hsr
    have h₁ : 0 ≤ l-s*l := by nlinarith [show s < 1 from hs]
    have h₂ := hw (l-s*l) ⟨h₁,le_of_lt hsr⟩
    simpa only [sub_sub_cancel,mul_div_cancel_right₀ _ hl.ne'] using h₂
  have hk : ContinuousAt (deriv (d.e ∘ A)) 1 :=
    (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  refine ⟨G,deriv (d.e ∘ A) 1,he,d.metric,?_⟩
  have hpos : (d.e ∘ A) 1 = extChartAt I8 q q := by rw [Function.comp_apply,ha,d.germ.origin]
  have hp : Tendsto (d.e ∘ A) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I8 q q)) := by
    simpa only [hpos] using (hd.continuousAt.continuousWithinAt (s:=Iio 1)).tendsto
  apply (hp.prodMk_nhds (hk.continuousWithinAt (s:=Iio 1)).tendsto).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp ha'))] with s hs h
  have hk' : extChartAt I8 q ∘ beam F z =ᶠ[𝓝 s] d.e ∘ A := by
    filter_upwards [h,Iio_mem_nhds (show s < 1 from hs)] with u hu hlt
    exact hu hlt
  exact Prod.ext hk'.eq_of_nhds.symm hk'.deriv_eq.symm

end BoundaryArea.Eight
end
end

/-! ## PullExtension -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 内点端点处的拉回与所选坐标图无关。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance canonicalTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

open Rigidity
variable {G : E → Form E} {B : E → E} {u : E → M}

def centerPull (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (u : E → M) (w : E) :=
  pulledMetric (metricIn I (u w)) (extChartAt I (u w) ∘ u) w

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
theorem Matches.pull (h : Matches I u q B z) (hd : ContDiffAt ℝ 1 B z)
    (he : EqOn G (metricIn I q) (range I)) (hi : u z ∈ I.interior M) :
    let A := extChartAt I (u z) ∘ u
    HasStrictFDerivAt A (fderiv ℝ A z) z ∧
      ∀ a b, centerPull I u z a b = pulledMetric G B z a b := by
  let T := extChartAt I (u z) ∘ (extChartAt I q).symm
  let A := extChartAt I (u z) ∘ u
  have hn := interior_chart h.1 hi
  have hp : u z ∈ (extChartAt I (u z)).source := mem_extChartAt_source _
  have hm := chart_pulls h.1 hp hn
  have ht : ContDiffAt ℝ 3 T (extChartAt I q (u z)) :=
    (change_smooth h.1 hp).contDiffAt (mem_interior_iff_mem_nhds.mp hn)
  rw [h.2.1] at hm ht hn
  have hu : A =ᶠ[𝓝 z] T ∘ B := (h.2.2 hi).fun_comp (extChartAt I (u z))
  have hs := ((ht.hasStrictFDerivAt (by norm_num)).comp z
    (hd.hasStrictFDerivAt le_rfl)).congr_of_eventuallyEq hu.symm
  have hx : T (B z) = extChartAt I (u z) (u z) := hu.eq_of_nhds.symm
  refine ⟨by rw [hs.hasFDerivAt.fderiv]; exact hs,?_⟩
  intro a b
  change metricIn I (u z) (extChartAt I (u z) (u z)) (fderiv ℝ A z a) (fderiv ℝ A z b) =
    G (B z) (fderiv ℝ B z a) (fderiv ℝ B z b)
  rw [he (interior_subset hn),hm.self_of_nhds,hs.hasFDerivAt.fderiv,← hx]
  rfl

theorem Matches.chart (h : Matches I u q B z) (hd : ContDiffAt ℝ 1 B z)
    (he : EqOn G (metricIn I q) (range I)) (hi : u z ∈ I.interior M)
    (hg : ∀ a b, pulledMetric G B z a b = inner ℝ a b) :
    ChartDifferential u z := by
  obtain ⟨h₁,h₂⟩ := h.pull hd he hi
  exact centered_differential hi h₁ (fun v => (h₂ v v).trans (hg v v))

end BoundaryArea.LC
end

/-! 用内点处拉回的径向极限定义末端值。极点的值单独从初始正规坐标取出。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance radialPullTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

open Rigidity
variable {G : E → Form E} {B : E → E} {u : E → M}

open Classical in
def limitPull (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (u : E → M) (K₀ : E → E → ℝ) (w a b : E) :=
  if w = 0 then K₀ a b else
    limUnder (𝓝[<] (1:ℝ)) (fun t => centerPull I u (t • w) a b)

omit [FiniteDimensional ℝ E] in
theorem pull_cont (hd : ContDiffAt ℝ 1 B z) (hg : MetricAt G (B z)) (a b : E) :
    ContinuousAt (fun w => pulledMetric G B w a b) z := by
  have hc := (hd.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuousAt
  exact ((hg.smooth.continuousAt.comp hd.continuousAt).clm_apply
    (hc.clm_apply continuousAt_const)).clm_apply (hc.clm_apply continuousAt_const)

variable {K₀ : E → E → ℝ}
omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
theorem limitPull_eq (hs : ShortCharts (I.interior M)) (hu : EqOn u F.F F.D)
    (hz : z ∈ F.D) (hn : z ≠ 0) (hd : ContDiffAt ℝ 1 B z)
    (he : EqOn G (metricIn I q) (range I)) (hg : MetricAt G (B z))
    (hh : ∀ᶠ w in 𝓝[F.D] z, Matches I u q B w) :
    limitPull I u K₀ z = pulledMetric G B z := by
  funext a b
  rw [limitPull,if_neg hn]
  have hl : Tendsto (fun t : ℝ => t • z) (𝓝[<] (1:ℝ)) (𝓝 z) := by
    simpa using ((continuous_id.smul (continuous_const (y:=z))).continuousWithinAt
      (s:=Iio (1:ℝ)) (x:=1)).tendsto
  apply Tendsto.limUnder_eq
  apply ((pull_cont hd hg a b).tendsto.comp hl).congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,hl.eventually (hd.eventually (by simp)),
    hl.eventually (eventually_nhdsWithin_iff.mp hh)] with t ht ht' hm
  have hw := F.star_D hz (Ioo_subset_Icc_self ht)
  have hi : u (t • z) ∈ I.interior M := by rw [hu hw]; exact F.before hs z hz hn t ht
  exact ((hm hw).pull ht' he hi).2 a b |>.symm

end BoundaryArea.LC
end

/-! 同一拉回度量在整个最短域上逐点具有开集上的局部表示。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance representedTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

open Rigidity
variable {G : E → Form E} {B : E → E} {u : E → M}

def Represents (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (u : E → M) (D : Set E) (K : E → E → E → ℝ) (z : E) : Prop :=
  ∃ (q : M) (G : E → Form E) (B : E → E), EqOn G (metricIn I q) (range I) ∧
    MetricAt G (B z) ∧ ContDiffAt ℝ 1 B z ∧
    ∀ᶠ w in 𝓝[D] z, Matches I u q B w ∧ K w = pulledMetric G B w

variable {K₀ : E → E → ℝ} {K : E → E → E → ℝ} {D : Set E}

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
theorem limitPull_represents (hs : ShortCharts (I.interior M)) (hu : EqOn u F.F F.D)
    (hd : ContDiffAt ℝ 1 B z) (he : EqOn G (metricIn I q) (range I))
    (hg : MetricAt G (B z)) (hh : ∀ᶠ w in 𝓝[F.D] z, Matches I u q B w)
    (h₀ : z = 0 → K₀ = pulledMetric G B 0) :
    Represents I u F.D (limitPull I u K₀) z := by
  refine ⟨q,G,B,he,hg,hd,?_⟩
  have hzero : ∀ᶠ w in 𝓝 z, w = 0 → K₀ = pulledMetric G B 0 := by
    by_cases e : z = 0
    · exact Eventually.of_forall fun _ _ => h₀ e
    exact (eventually_ne_nhds e).mono (fun _ hn h => (hn h).elim)
  have hv := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hh)
  filter_upwards [self_mem_nhdsWithin,hh,hzero.filter_mono nhdsWithin_le_nhds,
    hv.filter_mono nhdsWithin_le_nhds,(hd.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    (hd.continuousAt.eventually hg.eventually).filter_mono nhdsWithin_le_nhds] with w hw hw' h₁ h₂ h₃ h₄
  refine ⟨hw',?_⟩
  by_cases h : w = 0
  · subst w
    funext a b
    simp only [limitPull,if_true,h₁ rfl]
  exact limitPull_eq hs hu hw h h₃ he h₄ (eventually_nhdsWithin_iff.mpr h₂)

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem Represents.cont (h : Represents I u D K z) (hz : z ∈ D) (a b : E) :
    ContinuousWithinAt (fun w => K w a b) D z := by
  obtain ⟨_,_,_,_,hg,hd,hh⟩ := h
  have he := hh.mono (fun _ hw => congrFun (congrFun hw.2 a) b)
  exact (pull_cont hd hg a b).continuousWithinAt.congr_of_eventuallyEq_of_mem he hz

theorem Represents.chart (h : Represents I u D K z) (hz : z ∈ D)
    (hk : ∀ a b, K z a b = inner ℝ a b) (hi : u z ∈ I.interior M) :
    ChartDifferential u z := by
  obtain ⟨_,_,_,he,_,hd,hh⟩ := h
  obtain ⟨hm,ha⟩ := mem_of_mem_nhdsWithin hz hh
  rw [ha] at hk
  exact hm.chart hd he hi hk

end BoundaryArea.LC
end

/-! 保留局部极坐标的坐标表达，并验证其可作为延拓的初始数据。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance baseDataTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {r : ℝ} {g : Space 8 → Form (Space 8)} {B : Space 8 → Space 8}

structure DiskData (f : Polar (Space 8) p) (r : ℝ) (g : Space 8 → Form (Space 8))
    (B : Space 8 → Space 8) : Prop where
  pos : 0 < r
  domain : f.T = closedBall 0 r ∩ B ⁻¹' range I8
  coord : f.F = (extChartAt I8 (p:M)).symm ∘ B
  target : ∀ w ∈ f.T, B w ∈ (extChartAt I8 (p:M)).target
  smooth : ∀ w ∈ closedBall (0:Space 8) r, ContDiffAt ℝ 2 B w
  extension : EqOn g (metricIn I8 (p:M)) (range I8)
  regular : MetricAt g (B 0)
  pull : f.G = pulledMetric g B

theorem disk_data {d : NormalDisk g (extChartAt I8 (p:M) (p:M))}
    {L : Space 8 ≃L[ℝ] Space 8}
    (A : d.Radius L height8.h r) (he : EqOn g (metricIn I8 (p:M)) (range I8))
    (hL : ∀ a b, g (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    DiskData (A.polar he height8.model hL) r g (d.map L) :=
  ⟨A.pos,rfl,rfl,fun _ hw => A.at_end hw,A.smooth,he,by rw [d.zero]; exact d.metric,rfl⟩

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem DiskData.open_at (h : DiskData f r g B) (hz : z ∈ f.T)
    (hr : ‖z‖ < r) (hi : f.F z ∈ (I8).interior M) : f.T ∈ 𝓝 z := by
  let φ := extChartAt I8 (p:M)
  have hm := h.target z hz
  have hp : φ.symm (B z) ∈ (I8).interior M := by rw [h.coord] at hi; exact hi
  have hn := interior_chart (φ.map_target hm) hp
  rw [φ.right_inv hm] at hn
  have hb : z ∈ ball (0:Space 8) r := by rwa [mem_ball,dist_zero_right]
  rw [h.domain]
  exact inter_mem (closedBall_mem_nhds_of_mem hb)
    ((h.smooth z (ball_subset_closedBall hb)).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hn))

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem DiskData.seed (h : DiskData f r g B) (k : IsContinuation c f F) : Seed I8 F B := by
  refine ⟨h.smooth 0 (mem_closedBall_self h.pos.le),?_⟩
  rw [k.shortest]
  filter_upwards [k.near,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 h.pos)] with w hw hr
  let φ := extChartAt I8 (p:M)
  have hm := h.target w hw
  rw [k.agrees hw]
  refine ⟨by rw [h.coord]; exact φ.map_target hm,by rw [h.coord]; exact φ.right_inv hm,?_⟩
  intro hi
  rw [mem_ball,dist_zero_right] at hr
  exact mem_of_superset (h.open_at hw hr hi) k.contains

end BoundaryArea.Eight
end

/-! 新构造在原最短图的整个闭域上保持拉回值。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance compatibilityTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {r : ℝ} {g : Space 8 → Form (Space 8)} {B : Space 8 → Space 8}

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem DiskData.compatible (h : DiskData f r g B) (k : IsContinuation c f F)
    (hs : ShortCharts ((I8).interior M)) (hu : EqOn (continued I8 F) F.F F.D) :
    EqOn (limitPull I8 (continued I8 F) (f.G 0)) f.G f.T := by
  intro z hz
  by_cases hn : z = 0
  · subst z
    funext a b
    simp only [limitPull,if_true]
  have hf : z ∈ F.D := by rw [k.shortest]; exact k.contains hz
  have hl : ‖z‖ ≤ r := by
    rw [h.domain] at hz
    simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hc : EqOn (continued I8 F) f.F f.T := by
    intro w hw
    exact (hu (by rw [k.shortest]; exact k.contains hw)).trans (k.agrees hw)
  funext a b
  rw [limitPull,if_neg hn]
  apply Tendsto.limUnder_eq
  have hlim : Tendsto (fun t : ℝ => f.G (t • z) a b) (𝓝[<] (1:ℝ)) (𝓝 (f.G z a b)) := by
    have hdz : z ∈ f.toFlow.D := ⟨hz,by change dist (f.F z) (p:M) = ‖z‖; rw [← k.agrees hz]; exact hf.2⟩
    have hh : Tendsto (fun t : ℝ => t • z) (𝓝[<] (1:ℝ)) (𝓝[f.toFlow.D] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using ((continuous_id.smul (continuous_const (y:=z))).continuousWithinAt
        (s:=Iio (1:ℝ)) (x:=1)).tendsto,?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact f.toFlow.star_D hdz (Ioo_subset_Icc_self ht)
    exact (f.smoothMetric a b z hdz).tendsto.comp hh
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hv := Ioo_subset_Icc_self ht
  have hw := f.star z hz t hv
  have hi := F.before hs z hf hn t ht
  have hi' : f.F (t • z) ∈ (I8).interior M := by rw [← k.agrees hw]; exact hi
  have hr : ‖t • z‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht.2).trans_le hl
  have ho := h.open_at hw hr hi'
  have hx := h.target _ hw
  have ha : Matches I8 (continued I8 F) (p:M) B (t • z) := by
    unfold Matches
    rw [hc hw,h.coord]
    refine ⟨(extChartAt I8 (p:M)).map_target hx,(extChartAt I8 (p:M)).right_inv hx,?_⟩
    intro _
    rw [← h.coord]
    filter_upwards [ho] with w hw'
    exact hc hw'
  have hd := (h.smooth _ (by rw [mem_closedBall,dist_zero_right]; exact hr.le)).of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  rw [h.pull]
  exact ((ha.pull hd h.extension (by rw [hc hw]; exact hi')).2 a b).symm

end BoundaryArea.Eight
end

/-! 把最短域外的取值改为内点测地线的延拓，最短域、端点与弧长都保持不变。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance assembleTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {r : ℝ} {g : Space 8 → Form (Space 8)} {B : Space 8 → Space 8}

omit [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem IsContinuation.replace_map (k : IsContinuation c f F)
    (b : IsPoleBall c f r) {u : Space 8 → M} (he : EqOn u F.F F.D) :
    ∃ A : Flow (Space 8) (p:M), A.T = F.T ∧ A.D = F.D ∧ A.F = u ∧ IsContinuation c f A := by
  rw [k.shortest] at he
  let A : Flow (Space 8) (p:M) :=
    { F := u
      T := F.T
      closed := F.closed
      origin := (he (k.contains b.origin_mem)).trans F.origin
      cont := F.cont.congr he
      star := F.star
      speed := by
        intro w hw s hs t ht
        rw [he (F.star w hw s hs),he (F.star w hw t ht)]
        exact F.speed w hw s hs t ht }
  have hd : A.D = F.D := by
    ext z
    exact ⟨fun h => ⟨h.1,by change dist (F.F z) (p:M) = ‖z‖; rw [← he h.1]; exact h.2⟩,
      fun h => ⟨h.1,by change dist (u z) (p:M) = ‖z‖; rw [he h.1]; exact h.2⟩⟩
  refine ⟨A,rfl,hd,rfl,hd.trans k.shortest,k.contains,
    fun _ hw => (he (k.contains hw)).trans (k.agrees hw),k.near,k.inward,?_⟩
  intro l hl γ hγ h₀
  obtain ⟨θ,hθ,hw,ha⟩ := k.realizes hl γ hγ h₀
  refine ⟨θ,hθ,hw,?_⟩
  intro t ht
  have hm := F.star _ hw (t/l) ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩
  rw [smul_smul,div_mul_cancel₀ _ hl.ne'] at hm
  exact (he hm).trans (ha t ht)

theorem DiskData.globalize (h : DiskData f r g B) (k : IsContinuation c f F)
    (b : IsPoleBall c f r) (hc : (height8.boundaryForm M).lower 1) :
    ∃ P : Polar (Space 8) p, IsContinuation c f P.toFlow ∧ P.toFlow.D = F.D ∧
      EqOn P.F F.F F.D ∧ EqOn P.G f.G f.T ∧
      ∀ z ∈ P.toFlow.D, Represents I8 P.F P.toFlow.D P.G z := by
  have hs := wall_short hc
  let u := continued I8 F
  let K := limitPull I8 u (f.G 0)
  have he : EqOn u F.F F.D := fun _ hw => continued_eq hs hw
  have hh := h.seed k
  have hr : ∀ z ∈ F.D, Represents I8 u F.D K z := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      exact limitPull_represents hs he (hh.1.of_le (by norm_num)) h.extension h.regular
        (hh.matches hs) (fun _ => by rw [h.pull])
    obtain ⟨G,v,hg,hm,hv⟩ := end_record hc hz hn
    obtain ⟨A,hd,hA⟩ := last_patch hs hh hz hn (mem_extChartAt_source _) hg hm hv
    have hx : extChartAt I8 (F.F z) (F.F z) = A z := by
      rw [← (mem_of_mem_nhdsWithin hz hA).2.1,continued_eq hs hz]
    exact limitPull_represents hs he hd hg (by rw [← hx]; exact hm) hA (fun e => (hn e).elim)
  obtain ⟨A,_,hD,hF,hk⟩ := k.replace_map b he
  have ha : ∀ z ∈ A.D, Represents I8 A.F A.D K z := by rw [hD,hF]; exact hr
  let P : Polar (Space 8) p :=
    { toFlow := A
      G := K
      smoothMetric := fun a b z hz => (ha z hz).cont hz a b
      originChart := hk.origin_chart b
      radialChart := fun z hz => (ha z hz).chart hz }
  exact ⟨P,hk,hD,by change EqOn A.F _ _; rw [hF]; exact he,h.compatible k hs he,ha⟩

end BoundaryArea.Eight
end
end

/-! ## GlobalPolar -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 八维全局极坐标。端点覆盖流形，拉回在最短域的每一点都有局部公式。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance wholeTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

structure FullPolar (c : Dir) (P : Polar (Space 8) p) : Prop where
  localDisk : ∃ (f : Polar (Space 8) p) (r : ℝ), IsPoleBall c f r ∧
    IsContinuation c f P.toFlow ∧ EqOn P.G f.G f.T
  onto : P.F '' P.toFlow.D = univ
  metric : ∀ z ∈ P.toFlow.D, Represents I8 P.F P.toFlow.D P.G z

variable [CompactSpace M]

theorem full_of_disk {r δ : ℝ} {g : Space 8 → Form (Space 8)} {B : Space 8 → Space 8}
    (h : IsPoleBall c f r) (a : Captures c f δ) (hd : DiskData f r g B)
    (hc : (height8.boundaryForm M).lower 1) :
    ∃ P : Polar (Space 8) p, FullPolar c P ∧ IsContinuation c f P.toFlow ∧ EqOn P.G f.G f.T := by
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
def WithOrigin (c : Dir) (A : Polar (Space 8) p) : Prop :=
  ∃ (B : Space 8 → Space 8) (L : Space 8 ≃L[ℝ] Space 8),
    Seed I8 A.toFlow B ∧ HasFDerivAt B (L : Space 8 →L[ℝ] Space 8) 0 ∧
    (∀ a b, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) ∧
    ∀ z, inner ℝ z (c:Space 8) = ‖height8.raw (p:M)‖⁻¹ * height8.h (L z)

theorem normalized_polar8 (hc : (height8.boundaryForm M).lower 1)
    (p : (I8).boundary M) (c : Dir) :
    ∃ P : Polar (Space 8) p, FullPolar c P ∧ WithOrigin c P := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I8 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  have hb := height_bent hc p he hg
  obtain ⟨R,a⟩ := d.radius L he height8.model (height8.zero_height p) hb hL
  obtain ⟨r,A,hs⟩ := a.covers
  have h := ball_of_radius he hL ha A hs
  obtain ⟨δ,hδ⟩ := capture_of_radius he hL ha A hd' hb
  obtain ⟨P,hP,hF,_⟩ := full_of_disk h hδ (disk_data A he hL) hc
  refine ⟨P,hP,d.map L,L,(disk_data A he hL).seed hF,(d.strict L).hasFDerivAt,?_,ha⟩
  intro u v
  have hm : extChartAt I8 (p:M) (p:M) ∈ range I8 := mem_range_self _
  rw [← he hm]
  exact hL u v

theorem global_polar8 (hc : (height8.boundaryForm M).lower 1)
    (p : (I8).boundary M) (c : Dir) :
    ∃ P : Polar (Space 8) p, FullPolar c P := by
  obtain ⟨P,hP,_⟩ := normalized_polar8 hc p c
  exact ⟨P,hP⟩

end BoundaryArea.Eight
end

/-! 同一个全局极坐标上的测地线、可测出口及短段 Jacobi 比较。 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 4 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance fullShootTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


local instance fullShootThree : IsContMDiffRiemannianBundle I8 3 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)


variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem polar_shooting8 (hr : RicciSign I8 M) (hc : (height8.boundaryForm M).lower 1)
    (p : (I8).boundary M) (c : Dir) :
    ∃ (P : Polar (Space 8) p) (r : ℝ), FullPolar c P ∧
      Measurable (exitPoint P.toFlow) ∧ SurjOn (exitPoint P.toFlow) (facing c) ({p}ᶜ : Set ((I8).boundary M)) ∧
      (∀ q : M, (p:M) ≠ q →
        let l := dist (p:M) q
        ∃ θ ∈ facing c, l • (θ:Space 8) ∈ P.toFlow.D ∧ P.F (l • (θ:Space 8)) = q ∧
          let γ := fun t : ℝ => P.F (t • (θ:Space 8))
          UnitSegment γ l ∧ MapsTo γ (Ioo 0 l) ((I8).interior M) ∧
          ∀ t ∈ Ioo 0 l, InCharts I8 γ (fun s => mfderiv 𝓘(ℝ) I8 γ s 1) t ∧
            MDifferentiableAt 𝓘(ℝ) I8 γ t ∧ ‖mfderiv 𝓘(ℝ) I8 γ t 1‖^2 = 1 ∧
            ContDiffAt ℝ 2 (extChartAt I8 (γ t) ∘ γ) t) ∧
      ∀ θ ∈ facing c, ∃ ε ∈ Ioc 0 r, ∀ l ∈ Ioc 0 ε,
        ∃ (b : Columns I8 (fun t => P.F (t • (θ:Space 8))) l) (u : Space 8 → Coeff 7),
          l • (θ:Space 8) ∈ P.toFlow.D ∧ (∀ t ∈ Ioc 0 l, 0 < (b.J t).det) ∧
          (∀ s ∈ Icc 0 l, ∀ y z, P.G (s • (θ:Space 8)) y z = inner ℝ y z +
            ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) ∧
          (b.J l).det ≤ l^7 ∧
          ((b.J l).det = l^7 → ∀ s ∈ Icc 0 l, s • (θ:Space 8) ∈ P.K) := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(4:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=4) (by decide) p
  have hd' : ContDiffAt ℝ 4 G (extChartAt I8 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg (hd'.of_le (by norm_num))
  obtain ⟨L,hL,_,ha⟩ := pole_axis (p:=p) he c
  obtain ⟨R,a⟩ := d.radius L he height8.model (height8.zero_height p) (height_bent hc p he hg) hL
  obtain ⟨r,A,hs⟩ := a.covers
  let f := A.polar he height8.model hL
  have h := ball_of_radius he hL ha A hs
  obtain ⟨ρ,k⟩ := capture_of_radius he hL ha A (hd'.of_le (by norm_num)) (height_bent hc p he hg)
  obtain ⟨P,hP,hF,hG⟩ := full_of_disk h k (disk_data A he hL) hc
  refine ⟨P,r,hP,measurable_exit hc,exit_onto hc hF,fun _ hq => hF.chord hc hq,?_⟩
  intro θ hθ
  have hu := Angle.unit θ
  change 0 < inner ℝ (θ:Space 8) (c:Space 8) at hθ
  rw [ha] at hθ
  have hv := pos_of_mul_pos_right hθ (by positivity)
  obtain ⟨δ,hδ,hh⟩ := directed_data (p:=p) d L he hd' hL hu hv
  refine ⟨min δ r,⟨lt_min hδ A.pos,min_le_right _ _⟩,?_⟩
  intro l hl
  obtain ⟨b,u,hp,hx,hm⟩ := hh l ⟨hl.1,hl.2.trans (min_le_left _ _)⟩
  have hmem : ∀ s ∈ Icc 0 l, s • (θ:Space 8) ∈ f.toFlow.D := by
    intro s h
    unfold f
    rw [A.shortest]
    refine ⟨?_,hx s h⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1,hu,mul_one]
    exact h.2.trans (hl.2.trans (min_le_right _ _))
  have hfull (s : ℝ) (hs' : s ∈ Icc 0 l) : s • (θ:Space 8) ∈ P.toFlow.D := by
    rw [hF.shortest]
    exact hF.contains (hmem s hs').1
  have hloc (t : ℝ) (ht : t ∈ Ioo 0 l) : P.F (t • (θ:Space 8)) = f.F (t • (θ:Space 8)) :=
    hF.agrees (hmem t (Ioo_subset_Icc_self ht)).1
  let C : Columns I8 (fun t => P.F (t • (θ:Space 8))) l :=
    ⟨b.length,b.J,b.V,b.W,b.Z,b.K,b.dJ,b.dV,b.dW,b.cZ,b.cK,b.zero,b.speed,
      fun t ht => by rw [hloc t ht]; exact b.inside t ht,
      fun t ht => by rw [hloc t ht]; exact b.family t ht⟩
  have hmetric : ∀ s ∈ Icc 0 l, ∀ y z, P.G (s • (θ:Space 8)) y z = inner ℝ y z +
      ((C.variation.A s *ᵥ projected u y) ⬝ᵥ (C.variation.A s *ᵥ projected u z) -
        projected u y ⬝ᵥ projected u z) := by
    intro s ht y z
    rw [hG (hmem s ht).1]
    exact hm s ht y z
  have hf := columns_flat (f:=P) (θ:=(θ:Space 8)) hr C hp (projected u) hmetric
  refine ⟨C,projected u,hfull l ⟨hl.1.le,le_rfl⟩,hp,hmetric,hf.1,?_⟩
  exact fun hj s ht => ⟨hfull s ht,hf.2 hj s ht⟩

end BoundaryArea.Eight
end
end
