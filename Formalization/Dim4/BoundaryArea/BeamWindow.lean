import BoundaryArea.BeamArea

/-! 开弦上真实相空间记录的共同时间窗、角向微分的初值与局部变分方程。 -/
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
local instance windowTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable {r : ℝ} {B : E → E}

theorem Seed.ray_record (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 1 (fun w => recordAt I q (beam F w) t) z ∧
      ∀ᶠ w in 𝓝 z, beam F w t ∈ (extChartAt I q).source := by
  have hr := ht.1.trans ht.2
  have hc : ContDiffAt ℝ 1 (fun w : E => r • w) z := contDiffAt_const.smul contDiffAt_id
  have hk : t/r ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht.1 hr,(div_lt_one hr).mpr ht.2⟩
  have hw : ∀ᶠ w in 𝓝 z, r • w ∈ F.D := hc.continuousAt.preimage_mem_nhds hd
  have he (w : E) : beam F (r • w) (t/r) = beam F w t := by
    simp only [beam,smul_smul,div_mul_cancel₀ _ hr.ne']
  have hm : ∀ᶠ w in 𝓝 z, t • w ∈ F.D := by
    filter_upwards [hw] with w hw'
    simpa only [smul_smul,div_mul_cancel₀ _ hr.ne'] using F.star_D hw' (Ioo_subset_Icc_self hk)
  have hh : ∀ᶠ w in 𝓝 z, beam F w t ∈ (extChartAt I q).source := by
    have h₁ : Tendsto (fun w : E => t • w) (𝓝 z) (𝓝[F.D] (t • z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.smul continuous_id).tendsto _,hm⟩
    exact (((F.cont _ hm.self_of_nhds.1).mono (show F.D ⊆ F.T from fun _ hw' => hw'.1)).tendsto.comp h₁).eventually
      (eventually_mem_set.mpr (extChartAt_source_mem_nhds' hq))
  have hP := h.phase_smooth hs (mem_of_mem_nhds hd) (smul_ne_zero hr.ne' hn)
    hk (a:=1) hk.2 (by simpa only [one_smul] using hd) ((he z).symm ▸ hq)
  have hR := hP.comp z hc
  refine ⟨(hR.fst.prodMk ((contDiffAt_const (c:=r⁻¹)).smul hR.snd)).congr_of_eventuallyEq ?_,hh⟩
  filter_upwards [hw,hh,eventually_ne_nhds hn] with w hw' hq' hn'
  have hγ := beam_arc hs hr ht.2 ht.1 hw' hn'
  have hg := ((hγ.smooth t ⟨ht.1,le_rfl⟩).2.2 q hq').self_of_nhds
  have hd' : GeodesicAt (metricIn I q) (extChartAt I q ∘ beam F w)
      (deriv (extChartAt I q ∘ beam F w)) (t/r*r) := by rw [div_mul_cancel₀ _ hr.ne']; exact hg
  have hv := (hd'.scale (s:=t/r) (u:=r)).1.deriv
  have hfn : (fun s : ℝ => (extChartAt I q ∘ beam F w) (s*r)) =
      extChartAt I q ∘ beam F (r • w) := by
    funext s
    simp only [beam,Function.comp_apply,smul_smul]
  simp only [hfn,div_mul_cancel₀ _ hr.ne'] at hv
  refine Prod.ext (congrArg (extChartAt I q) (he w).symm) ?_
  change deriv (extChartAt I q ∘ beam F w) t =
    r⁻¹ • deriv (extChartAt I q ∘ beam F (r • w)) (t/r)
  rw [hv,inv_smul_smul₀ hr.ne']

def JacobiPhase (g : E → Form E) (Φ : (E × E) × ℝ → E × E)
    (w : (E × E) × ℝ) : Prop :=
  ContDiffAt ℝ 2 Φ w ∧ Runs g Φ w ∧
    let c := fun y => (Φ y).1
    let j := ((0:E × E),(1:ℝ))
    ∀ d : E × E, nabla g c j (nabla g c j (partialD (d,(0:ℝ)) c)) w +
      curvatureForm (gamma g (c w)) (fderiv ℝ (gamma g) (c w))
        (partialD (d,(0:ℝ)) c w) (Φ w).2 (Φ w).2 = 0


omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem ray_chain {f : E → E} {P : E → E × E} {Φ : (E × E) × ℝ → E × E}
    (ht : t ≠ 0) (hP : ContDiffAt ℝ 1 P z) (hΦ : ContDiffAt ℝ 2 Φ (P z,b))
    (he : ∀ᶠ w in 𝓝 z, f (t • w) = (Φ (P w,b)).1) (v : E) :
    fderiv ℝ f (t • z) (t • v) =
      partialD (fderiv ℝ P z v,(0:ℝ)) (fun y => (Φ y).1) (P z,b) := by
  let G := t⁻¹ • ContinuousLinearMap.id ℝ E
  let D := fun w => (P w,b)
  have hD := (hP.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hasFDerivAt_const b z (𝕜:=ℝ))
  have hJ := (hΦ.fst.differentiableAt (by norm_num)).hasFDerivAt.comp z hD
  have hz : G (t • z) = z := inv_smul_smul₀ ht z
  have hJ' : HasFDerivAt ((fun y => (Φ y).1) ∘ D)
      ((fderiv ℝ (fun y => (Φ y).1) (P z,b)).comp ((fderiv ℝ P z).prod 0)) (G (t • z)) := by
    rw [hz]; exact hJ
  have hh := hJ'.comp (t • z) G.hasFDerivAt
  have hl : f =ᶠ[𝓝 (t • z)] (fun y => (Φ y).1) ∘ D ∘ G := by
    have hc : Tendsto G (𝓝 (t • z)) (𝓝 z) := by simpa only [hz] using G.continuous.tendsto (t • z)
    filter_upwards [hc.eventually he] with w hw
    rw [show t • G w = w from smul_inv_smul₀ ht w] at hw
    exact hw
  rw [hl.fderiv_eq]
  change fderiv ℝ (((fun y => (Φ y).1) ∘ D) ∘ G) (t • z) (t • v) = _
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,show G (t • v) = v from inv_smul_smul₀ ht v]
  rfl


omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
omit [FiniteDimensional ℝ E] in
theorem Seed.first_variation (h : Seed I F B) {L : E →L[ℝ] E} (hl : HasFDerivAt B L 0)
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), F.D ∈ 𝓝 (s • z)) (v : E) :
    let V := fun s : ℝ => fderiv ℝ (extChartAt I p ∘ F.F) (s • z) (s • v)
    V 0 = 0 ∧ HasDerivWithinAt V (L v) (Ici 0) 0 ∧
      ∃ W : ℝ → E, ContDiffAt ℝ 1 W 0 ∧ W 0 = L v ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), V s = s • W s := by
  let V := fun s : ℝ => fderiv ℝ (extChartAt I p ∘ F.F) (s • z) (s • v)
  let W := fun s : ℝ => fderiv ℝ B (s • z) v
  have he : V 0 = 0 := by simp [V]
  have hW : W 0 = L v := by simp [W,hl.fderiv]
  have hc : ContDiffAt ℝ 1 (fun s : ℝ => s • z) 0 := contDiffAt_id.smul contDiffAt_const
  have hB := h.1.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hw : ContDiffAt ℝ 1 W 0 :=
    ((show ContDiffAt ℝ 1 (fderiv ℝ B) ((0:ℝ) • z) by rw [zero_smul]; exact hB).comp (f:=fun s : ℝ => s • z) (0:ℝ) hc).clm_apply contDiffAt_const
  have ht : Tendsto (fun s : ℝ => s • z) (𝓝[>] (0:ℝ)) (𝓝 (0:E)) := by
    simpa only [zero_smul] using hc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have h₀ := eventually_nhdsWithin_iff.mp h.2
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), V s = s • W s := by
    filter_upwards [hd,ht.eventually (eventually_eventually_nhds.mpr h₀)] with s hs hk
    have hG : extChartAt I p ∘ F.F =ᶠ[𝓝 (s • z)] B := by
      filter_upwards [hs,hk] with x hx hx'
      exact (hx' hx).2.1
    simp only [V,W,hG.fderiv_eq,map_smul]
  have hV : HasDerivAt (fun s : ℝ => s • W s) (L v) 0 := by
    simpa only [one_smul,zero_smul,hW,add_zero,zero_add] using
      (hasDerivAt_id' (0:ℝ)).smul (hw.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨he,hV.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp),W,hw,hW,hh⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp hh)] with s hs he'
  rcases (show 0 ≤ s from hs).eq_or_lt with h₁|h₁
  · subst s; simp
  · exact he' h₁

/-- 同一窗口在起始时刻以后的任意紧子段内都能拼接，并且给出相同的真实记录。 -/
theorem Seed.flow_window (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) :
    ∃ a ∈ Ioo 0 t, ∃ Φ : (E × E) × ℝ → E × E,
      let P := fun w => recordAt I q (beam F w) a
      ContDiffAt ℝ 1 P z ∧
      ∀ᶠ y in 𝓝 (z,t), let w := y.1; let s := y.2;
        recordAt I q (beam F w) s = Φ (P w,s-a) ∧ (∀ᶠ y' in 𝓝 (P w,s-a), JacobiPhase g Φ y' ∧ MetricAt g (Φ y').1) := by
  let U := interior (extChartAt I q).target
  let X := recordAt I q (beam F z) t
  have hr := ht.1.trans ht.2
  have hγ := beam_arc hs hr ht.2 ht.1 (mem_of_mem_nhds hd) hn
  have hk := hγ.smooth t ⟨ht.1,le_rfl⟩
  have hU : U ∈ 𝓝 X.1 := isOpen_interior.mem_nhds (chart_open_at hq hk.2.1)
  obtain ⟨Φ,hΦ⟩ := flow_jacobi (x:=X.1) hg h3 X.2
  have he : Φ (X,0) = X := hΦ.self_of_nhds.2.1.1
  have hc : Tendsto (fun y => (Φ y).1) (𝓝 (X,0)) (𝓝 X.1) := by
    simpa only [he] using (show ContinuousAt Φ (X,0) from hΦ.self_of_nhds.1.continuousAt).fst.tendsto
  have H : ∀ᶠ y in 𝓝 (X,(0:ℝ)), JacobiPhase g Φ y ∧ (Φ y).1 ∈ U ∧ MetricAt g (Φ y).1 :=
    hΦ.and ((hc.eventually (eventually_mem_set.mpr hU)).and (hc.eventually hg.eventually))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_eventually_nhds.mpr H)
  have hx : ∀ᶠ a in 𝓝 t, dist (recordAt I q (beam F z) a) X < δ :=
    (hk.record hq).preimage_mem_nhds (ball_mem_nhds _ hδ)
  have hq' := hk.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)
  obtain ⟨a,ha,ha',ha'',hq''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).and
    (((eventually_mem_set.mpr (Ioi_mem_nhds (show t-δ < t by linarith))).and
      (hx.and (eventually_mem_set.mpr hq'))).filter_mono nhdsWithin_le_nhds)).exists
  let P := fun w => recordAt I q (beam F w) a
  have hta : t < a+δ := by linarith [show t-δ < a from ha']
  obtain ⟨hP,hQ⟩ := h.ray_record hs hn hd ⟨ha.1,ha.2.trans ht.2⟩ hq''
  have hw : ∀ᶠ w in 𝓝 z, r • w ∈ F.D :=
    (continuous_const.smul continuous_id : Continuous (fun w : E => r • w)).continuousAt.preimage_mem_nhds hd
  have hN : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ r • w ∈ F.D ∧ beam F w a ∈ (extChartAt I q).source ∧
      P w ∈ ball X δ := (eventually_ne_nhds hn).and (hw.and (hQ.and
        (eventually_mem_set.mpr (hP.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ha'')))))
  refine ⟨a,ha,Φ,hP,?_⟩
  filter_upwards [continuousAt_fst.eventually hN,
    continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds ha.2 ht.2),
    continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hta)] with y hy hy' hy''
  let w := y.1
  let s := y.2
  have has : a < s := hy'.1
  have hsr : s < r := hy'.2
  have hsδ : s < a+δ := hy''
  let Y := fun l : ℝ => Φ (P w,l-a)
  have hY (l : ℝ) (hl : |l-a| < δ) :
      JacobiPhase g Φ (P w,l-a) ∧ (Y l).1 ∈ U ∧ MetricAt g (Y l).1 := by
    apply Eventually.self_of_nhds (hb (P w,l-a) ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy.2.2.2,by simpa only [Real.dist_eq,sub_zero] using hl⟩
  have hδ' (l : ℝ) (hl : l ∈ Icc a s) : |l-a| < δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
    linarith [hl.2]
  have hA := beam_arc hs hr (ha.2.trans ht.2) ha.1 hy.2.1 hy.1
  have hB := beam_arc hs hr hsr (ha.1.trans has) hy.2.1 hy.1
  have h0 : Y a = P w := by
    have h0' := (hY a (by simpa using hδ)).1.2.1.1
    simpa only [Y,sub_self] using h0'
  have hh (l : ℝ) (hl : l ∈ Icc a s) : ∀ᶠ b in 𝓝 l, MetricAt g (Y b).1 ∧
      GeodesicAt g (fun v => (Y v).1) (fun v => (Y v).2) b := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually
      (gt_mem_nhds (hδ' l hl))] with b h'
    have h₁ := hY b h'
    exact ⟨h₁.2.2,GeodesicAt.move (s:=b) (u:=a)
      (c:=fun u => (Φ (P w,u)).1) (v:=fun u => (Φ (P w,u)).2) h₁.1.2.1.2⟩
  obtain ⟨η,hη,_,heη⟩ := hA.splice (g:=g) (x:=fun v => (Y v).1) (v:=fun v => (Y v).2)
    hy.2.2.1 hge h0.symm has.le hh (fun v hv => (hY v (hδ' v hv)).2.1)
  refine ⟨(hB.same_record hη q).trans heη,?_⟩
  have hb' : (P w,s-a) ∈ ball (X,(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy.2.2.2,by simpa only [Real.dist_eq,sub_zero] using hδ' s (right_mem_Icc.mpr has.le)⟩
  exact (hb _ hb').mono fun _ hh' => ⟨hh'.1,hh'.2.2⟩

theorem Seed.variation_window (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) :
    ∃ a ∈ Ioo 0 t, ∃ Φ : (E × E) × ℝ → E × E,
      let P := fun w => recordAt I q (beam F w) a
      ContDiffAt ℝ 1 P z ∧ ∀ᶠ s in 𝓝 t,
        recordAt I q (beam F z) s = Φ (P z,s-a) ∧ (∀ᶠ y' in 𝓝 (P z,s-a), JacobiPhase g Φ y' ∧ MetricAt g (Φ y').1) ∧
        ∀ v, fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v) =
          partialD (fderiv ℝ P z v,(0:ℝ)) (fun y => (Φ y).1) (P z,s-a) := by
  obtain ⟨a,ha,Φ,hP,hY⟩ := h.flow_window hs hn hd ht hq hge hg h3
  let P := fun w => recordAt I q (beam F w) a
  refine ⟨a,ha,Φ,hP,?_⟩
  have hh := eventually_eventually_nhds.mpr hY
  have hc : ContinuousAt (fun s : ℝ => (z,s)) t := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually hh,Ioi_mem_nhds ht.1] with s h₁ h₂
  have hw : ContinuousAt (fun w : E => (w,s)) z := continuousAt_id.prodMk_nhds continuousAt_const
  have he := hw.eventually h₁
  obtain ⟨he₁,he₂⟩ := he.self_of_nhds
  exact ⟨he₁,he₂,fun v => ray_chain (f:=extChartAt I q ∘ F.F) (P:=P) (Φ:=Φ)
    (b:=s-a) (show 0 < s from h₂).ne' hP he₂.self_of_nhds.1.1 (he.mono fun _ hy => congrArg Prod.fst hy.1) v⟩


def JacobiSystem (g : E → Form E) (x v Y Z : ℝ → E) (s : ℝ) : Prop :=
  HasDerivAt Y (Z s - gamma g (x s) (v s) (Y s)) s ∧
  HasDerivAt Z (-curvatureForm (gamma g (x s)) (fderiv ℝ (gamma g) (x s))
    (Y s) (v s) (v s) - gamma g (x s) (v s) (Z s)) s

theorem JacobiPhase.slice {g : E → Form E} {Φ : (E × E) × ℝ → E × E}
    {X : E × E} (d : E × E)
    (H : ∀ᶠ y in 𝓝 (X,t-a), JacobiPhase g Φ y ∧ MetricAt g (Φ y).1) :
    let c := fun y => (Φ y).1
    let j := ((0:E × E),(1:ℝ))
    let i := (d,(0:ℝ))
    let A := fun s => (X,s-a)
    JacobiSystem g (fun s => c (A s)) (fun s => (Φ (A s)).2)
      (partialD i c ∘ A) (nabla g c j (partialD i c) ∘ A) t := by
  let c := fun y => (Φ y).1
  let V := fun y => (Φ y).2
  let j := ((0:E × E),(1:ℝ))
  let i := (d,(0:ℝ))
  let A := fun s => (X,s-a)
  have hA : HasDerivAt A j t := (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' t).sub_const a)
  obtain ⟨⟨hΦ,_,hj⟩,hg⟩ := H.self_of_nhds
  have he : partialD j c =ᶠ[𝓝 (A t)] V :=
    H.mono fun _ h => time_phase h.1.1.fst h.1.2.1.2.1
  have he' : nabla g c j (partialD i c) =ᶠ[𝓝 (A t)] nabla g c i V := by
    filter_upwards [H,eventually_eventually_nhds.mpr he] with y hy hy'
    have e : partialD j c =ᶠ[𝓝 y] V := hy'
    exact (exchange (c:=c) hy.2 hy.1.1.fst j i).trans (nabla_local e g c i)
  have hZ : ContDiffAt ℝ 1 (nabla g c j (partialD i c)) (A t) :=
    (nabla_diff (c:=c) (W:=V) hg hΦ.fst hΦ.snd i).congr_of_eventuallyEq he'
  have hY : ContDiffAt ℝ 1 (partialD i c) (A t) := partialD_smooth i hΦ.fst
  have hd (W : (E × E) × ℝ → E) (hw : ContDiffAt ℝ 1 W (A t)) :
      HasDerivAt (W ∘ A) (nabla g c j W (A t) - gamma g (c (A t)) (V (A t)) (W (A t))) t := by
    rw [nabla,he.eq_of_nhds,add_sub_cancel_right]
    exact (hw.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t hA
  refine ⟨hd _ hY,?_⟩
  have h₂ := hd _ hZ
  have hk : nabla g c j (nabla g c j (partialD i c)) (A t) =
      -curvatureForm (gamma g (c (A t))) (fderiv ℝ (gamma g) (c (A t)))
        (partialD i c (A t)) (V (A t)) (V (A t)) :=
    eq_neg_of_add_eq_zero_left (hj d)
  rw [hk] at h₂
  exact h₂


theorem Seed.jacobi_system (h : Seed I F B) (hs : ShortCharts (I.interior M))
    (hn : z ≠ 0) (hd : F.D ∈ 𝓝 (r • z)) (ht : t ∈ Ioo 0 r)
    (hq : beam F z t ∈ (extChartAt I q).source) {g : E → Form E}
    (hge : EqOn g (metricIn I q) (range I)) (hg : MetricAt g (extChartAt I q (beam F z t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I q (beam F z t))) (v : E) :
    let x := extChartAt I q ∘ beam F z
    let Y := fun s : ℝ => fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v)
    ∃ Z, ∀ᶠ s in 𝓝 t, JacobiSystem g x (deriv x) Y Z s := by
  obtain ⟨a,_,Φ,_,hY⟩ := h.variation_window hs hn hd ht hq hge hg h3
  let P := fun w => recordAt I q (beam F w) a
  let A := fun s => (P z,s-a)
  let c := fun y => (Φ y).1
  let j := ((0:E × E),(1:ℝ))
  let i := (fderiv ℝ P z v,(0:ℝ))
  let Y := fun s : ℝ => fderiv ℝ (extChartAt I q ∘ F.F) (s • z) (s • v)
  let x := extChartAt I q ∘ beam F z
  let Z := nabla g c j (partialD i c) ∘ A
  refine ⟨Z,?_⟩
  have he : Y =ᶠ[𝓝 t] partialD i c ∘ A := hY.mono fun _ hh => hh.2.2 v
  filter_upwards [hY,eventually_eventually_nhds.mpr he] with s hh he'
  have h₁ : Y =ᶠ[𝓝 s] partialD i c ∘ A := he'
  have h₂ : x s = c (A s) := congrArg Prod.fst hh.1
  have h₃ : deriv x s = (Φ (A s)).2 := congrArg Prod.snd hh.1
  obtain ⟨hy,hz⟩ := JacobiPhase.slice (a:=a) (t:=s) (X:=P z) (fderiv ℝ P z v) hh.2.1
  change JacobiSystem g x (deriv x) Y Z s
  rw [JacobiSystem,h₂,h₃,h₁.eq_of_nhds]
  exact ⟨hy.congr_of_eventuallyEq h₁,hz⟩

end BoundaryArea.LC
end
