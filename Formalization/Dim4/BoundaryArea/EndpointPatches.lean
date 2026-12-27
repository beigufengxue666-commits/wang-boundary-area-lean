import BoundaryArea.GeoTrace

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
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance reverseTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

theorem reverse_disk (hc : (height4.boundaryForm M).lower 1) (q : M) :
    ∃ (G : Space 4 → Form (Space 4)) (d : NormalDisk G (extChartAt I4 q q)),
      EqOn G (metricIn I4 q) (range I4) ∧ ∃ r : ℝ, 0 < r ∧
        ∀ l ∈ Ioc 0 r, ∀ σ : ℝ → M, UnitSegment σ l → σ 0 = q →
          ∃ w, ∀ s ∈ Icc 0 l, extChartAt I4 q (σ s) = d.e (s • w) := by
  by_cases hi : q ∈ (I4).interior M
  · obtain ⟨d,hd⟩ := center_disk hi
    have hg := (metricIn_order (k:=3) I4 q).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨r,hr,hh⟩ := d.log_segment (fun _ _ => rfl) hg hd
    refine ⟨_,d,fun _ _ => rfl,r,hr,?_⟩
    intro l hl σ hσ hq
    obtain ⟨w,_,hw⟩ := hh l hl σ hq hσ
    exact ⟨w,fun s hs => (hw s hs).2.1⟩
  have hq : q ∈ (I4).boundary M := by rwa [← ModelWithCorners.compl_interior]
  let b : (I4).boundary M := ⟨q,hq⟩
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) b
  have hd' : ContDiffAt ℝ 3 G (extChartAt I4 q q) := by simpa using hd
  obtain ⟨d⟩ := normal_disk hg hd'
  obtain ⟨r,hr,hh⟩ := d.start_ray he hd' height4.model (height4.zero_height b)
    (height_bent hc b he hg)
  refine ⟨G,d,he,r,hr,?_⟩
  intro l hl σ hσ h₀
  obtain ⟨w,_,_,hw⟩ := hh l hl σ hσ h₀
  exact ⟨w,fun s hs => (hw s hs).2⟩

theorem end_record (hc : (height4.boundaryForm M).lower 1) (hz : z ∈ F.D) (hn : z ≠ 0) :
    let q := F.F z
    ∃ (G : Space 4 → Form (Space 4)) (v : Space 4),
      EqOn G (metricIn I4 q) (range I4) ∧ MetricAt G (extChartAt I4 q q) ∧
      Tendsto (recordAt I4 q (beam F z)) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I4 q q,v)) := by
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
  have ha' : extChartAt I4 q ∘ beam F z =ᶠ[𝓝[<] (1:ℝ)] d.e ∘ A := by
    filter_upwards [self_mem_nhdsWithin,hlimit.eventually (gt_mem_nhds (lt_min hl hr))] with s hs hsr
    have h₁ : 0 ≤ l-s*l := by nlinarith [show s < 1 from hs]
    have h₂ := hw (l-s*l) ⟨h₁,le_of_lt hsr⟩
    simpa only [sub_sub_cancel,mul_div_cancel_right₀ _ hl.ne'] using h₂
  have hk : ContinuousAt (deriv (d.e ∘ A)) 1 :=
    (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  refine ⟨G,deriv (d.e ∘ A) 1,he,d.metric,?_⟩
  have hpos : (d.e ∘ A) 1 = extChartAt I4 q q := by rw [Function.comp_apply,ha,d.germ.origin]
  have hp : Tendsto (d.e ∘ A) (𝓝[<] (1:ℝ)) (𝓝 (extChartAt I4 q q)) := by
    simpa only [hpos] using (hd.continuousAt.continuousWithinAt (s:=Iio 1)).tendsto
  apply (hp.prodMk_nhds (hk.continuousWithinAt (s:=Iio 1)).tendsto).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp ha'))] with s hs h
  have hk' : extChartAt I4 q ∘ beam F z =ᶠ[𝓝 s] d.e ∘ A := by
    filter_upwards [h,Iio_mem_nhds (show s < 1 from hs)] with u hu hlt
    exact hu hlt
  exact Prod.ext hk'.eq_of_nhds.symm hk'.deriv_eq.symm

end BoundaryArea.Four
end
