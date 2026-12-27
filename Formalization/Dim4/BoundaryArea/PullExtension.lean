import BoundaryArea.EndpointPatches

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
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance baseDataTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {r : ℝ} {g : Space 4 → Form (Space 4)} {B : Space 4 → Space 4}

structure DiskData (f : Polar (Space 4) p) (r : ℝ) (g : Space 4 → Form (Space 4))
    (B : Space 4 → Space 4) : Prop where
  pos : 0 < r
  domain : f.T = closedBall 0 r ∩ B ⁻¹' range I4
  coord : f.F = (extChartAt I4 (p:M)).symm ∘ B
  target : ∀ w ∈ f.T, B w ∈ (extChartAt I4 (p:M)).target
  smooth : ∀ w ∈ closedBall (0:Space 4) r, ContDiffAt ℝ 2 B w
  extension : EqOn g (metricIn I4 (p:M)) (range I4)
  regular : MetricAt g (B 0)
  pull : f.G = pulledMetric g B

theorem disk_data {d : NormalDisk g (extChartAt I4 (p:M) (p:M))}
    {L : Space 4 ≃L[ℝ] Space 4}
    (A : d.Radius L height4.h r) (he : EqOn g (metricIn I4 (p:M)) (range I4))
    (hL : ∀ a b, g (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    DiskData (A.polar he height4.model hL) r g (d.map L) :=
  ⟨A.pos,rfl,rfl,fun _ hw => A.at_end hw,A.smooth,he,by rw [d.zero]; exact d.metric,rfl⟩

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem DiskData.open_at (h : DiskData f r g B) (hz : z ∈ f.T)
    (hr : ‖z‖ < r) (hi : f.F z ∈ (I4).interior M) : f.T ∈ 𝓝 z := by
  let φ := extChartAt I4 (p:M)
  have hm := h.target z hz
  have hp : φ.symm (B z) ∈ (I4).interior M := by rw [h.coord] at hi; exact hi
  have hn := interior_chart (φ.map_target hm) hp
  rw [φ.right_inv hm] at hn
  have hb : z ∈ ball (0:Space 4) r := by rwa [mem_ball,dist_zero_right]
  rw [h.domain]
  exact inter_mem (closedBall_mem_nhds_of_mem hb)
    ((h.smooth z (ball_subset_closedBall hb)).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hn))

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem DiskData.seed (h : DiskData f r g B) (k : IsContinuation c f F) : Seed I4 F B := by
  refine ⟨h.smooth 0 (mem_closedBall_self h.pos.le),?_⟩
  rw [k.shortest]
  filter_upwards [k.near,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 h.pos)] with w hw hr
  let φ := extChartAt I4 (p:M)
  have hm := h.target w hw
  rw [k.agrees hw]
  refine ⟨by rw [h.coord]; exact φ.map_target hm,by rw [h.coord]; exact φ.right_inv hm,?_⟩
  intro hi
  rw [mem_ball,dist_zero_right] at hr
  exact mem_of_superset (h.open_at hw hr hi) k.contains

end BoundaryArea.Four
end

/-! 新构造在原最短图的整个闭域上保持拉回值。 -/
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

local instance compatibilityTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {r : ℝ} {g : Space 4 → Form (Space 4)} {B : Space 4 → Space 4}

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem DiskData.compatible (h : DiskData f r g B) (k : IsContinuation c f F)
    (hs : ShortCharts ((I4).interior M)) (hu : EqOn (continued I4 F) F.F F.D) :
    EqOn (limitPull I4 (continued I4 F) (f.G 0)) f.G f.T := by
  intro z hz
  by_cases hn : z = 0
  · subst z
    funext a b
    simp only [limitPull,if_true]
  have hf : z ∈ F.D := by rw [k.shortest]; exact k.contains hz
  have hl : ‖z‖ ≤ r := by
    rw [h.domain] at hz
    simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hc : EqOn (continued I4 F) f.F f.T := by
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
  have hi' : f.F (t • z) ∈ (I4).interior M := by rw [← k.agrees hw]; exact hi
  have hr : ‖t • z‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht.2).trans_le hl
  have ho := h.open_at hw hr hi'
  have hx := h.target _ hw
  have ha : Matches I4 (continued I4 F) (p:M) B (t • z) := by
    unfold Matches
    rw [hc hw,h.coord]
    refine ⟨(extChartAt I4 (p:M)).map_target hx,(extChartAt I4 (p:M)).right_inv hx,?_⟩
    intro _
    rw [← h.coord]
    filter_upwards [ho] with w hw'
    exact hc hw'
  have hd := (h.smooth _ (by rw [mem_closedBall,dist_zero_right]; exact hr.le)).of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  rw [h.pull]
  exact ((ha.pull hd h.extension (by rw [hc hw]; exact hi')).2 a b).symm

end BoundaryArea.Four
end

/-! 把最短域外的取值改为内点测地线的延拓，最短域、端点与弧长都保持不变。 -/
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

local instance assembleTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {r : ℝ} {g : Space 4 → Form (Space 4)} {B : Space 4 → Space 4}

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem IsContinuation.replace_map (k : IsContinuation c f F)
    (b : IsPoleBall c f r) {u : Space 4 → M} (he : EqOn u F.F F.D) :
    ∃ A : Flow (Space 4) (p:M), A.T = F.T ∧ A.D = F.D ∧ A.F = u ∧ IsContinuation c f A := by
  rw [k.shortest] at he
  let A : Flow (Space 4) (p:M) :=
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
    (b : IsPoleBall c f r) (hc : (height4.boundaryForm M).lower 1) :
    ∃ P : Polar (Space 4) p, IsContinuation c f P.toFlow ∧ P.toFlow.D = F.D ∧
      EqOn P.F F.F F.D ∧ EqOn P.G f.G f.T ∧
      ∀ z ∈ P.toFlow.D, Represents I4 P.F P.toFlow.D P.G z := by
  have hs := wall_short hc
  let u := continued I4 F
  let K := limitPull I4 u (f.G 0)
  have he : EqOn u F.F F.D := fun _ hw => continued_eq hs hw
  have hh := h.seed k
  have hr : ∀ z ∈ F.D, Represents I4 u F.D K z := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      exact limitPull_represents hs he (hh.1.of_le (by norm_num)) h.extension h.regular
        (hh.matches hs) (fun _ => by rw [h.pull])
    obtain ⟨G,v,hg,hm,hv⟩ := end_record hc hz hn
    obtain ⟨A,hd,hA⟩ := last_patch hs hh hz hn (mem_extChartAt_source _) hg hm hv
    have hx : extChartAt I4 (F.F z) (F.F z) = A z := by
      rw [← (mem_of_mem_nhdsWithin hz hA).2.1,continued_eq hs hz]
    exact limitPull_represents hs he hd hg (by rw [← hx]; exact hm) hA (fun e => (hn e).elim)
  obtain ⟨A,_,hD,hF,hk⟩ := k.replace_map b he
  have ha : ∀ z ∈ A.D, Represents I4 A.F A.D K z := by rw [hD,hF]; exact hr
  let P : Polar (Space 4) p :=
    { toFlow := A
      G := K
      smoothMetric := fun a b z hz => (ha z hz).cont hz a b
      originChart := hk.origin_chart b
      radialChart := fun z hz => (ha z hz).chart hz }
  exact ⟨P,hk,hD,by change EqOn A.F _ _; rw [hF]; exact he,h.compatible k hs he,ha⟩

end BoundaryArea.Four
end
