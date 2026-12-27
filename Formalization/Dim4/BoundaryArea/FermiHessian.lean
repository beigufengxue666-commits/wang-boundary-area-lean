import BoundaryArea.FermiChart

/-! 由边界第二基本形式下界得到局部深度 Hessian 的上、下界，并验证深度的符号。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

def ConvexWall (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ v, h v = 0 → g x v v ≤ (spanNorm g h x)⁻¹ * h (gamma g x v v)

variable [FiniteDimensional ℝ E]
theorem homogeneous_sign
    {Q P : E → E → ℝ} (hq : ∀ v, ContinuousAt (fun z : E × E => Q z.1 z.2) (x,v))
    (hp : ∀ v, ContinuousAt (fun z : E × E => P z.1 z.2) (x,v))
    (hd : ∀ y v (t : ℝ), Q y (t • v) = t^2 * Q y v)
    (hl : ∀ y v (t : ℝ), P y (t • v) = t * P y v)
    (h₀ : ∀ v, v ≠ 0 → P x v = 0 → 0 < Q x v) :
    ∀ᶠ y in 𝓝 x, ∀ v, P y v = 0 → 0 ≤ Q y v := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0:E) 1, P y v ≠ 0 ∨ 0 < Q y v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro he; simp [he] at hv
    by_cases he : P x v = 0
    · exact ((hq v).eventually (eventually_gt_nhds (h₀ v hn he))).mono fun _ hz => Or.inr hz
    · exact ((hp v).eventually_ne he).mono fun _ hz => Or.inl hz
  filter_upwards [hs] with y hy
  intro v hv
  by_cases he : v = 0
  · have ha := hd y v 0
    simpa [he] using (le_of_eq ha.symm)
  have hn := norm_pos_iff.mpr he
  have ha := hy (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])
  have hb := ha.resolve_left (by rw [hl,hv,mul_zero];simp)
  rw [hd] at hb
  exact (pos_of_mul_pos_right hb (sq_nonneg _)).le

omit [FiniteDimensional ℝ E] in
theorem metric_cont (hg : MetricAt g x) (v : E) :
    ContinuousAt (fun z : E × E => g z.1 z.2 z.2) (x,v) :=
  ((hg.smooth.continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd

theorem hessian_cont {ρ : E → ℝ} (hg : MetricAt g x) (hr : ContDiffAt ℝ 2 ρ x) (v : E) :
    ContinuousAt (fun z : E × E => hessian g ρ z.1 z.2 z.2) (x,v) := by
  have hd := hr.fderiv_right (m:=1) (by norm_num)
  have hh := hd.fderiv_right (m:=0) (by norm_num)
  have h₁ : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ ρ) z.1) (x,v) :=
    hh.continuousAt.comp continuousAt_fst
  have h₂ : ContinuousAt (fun z : E × E => gamma g z.1) (x,v) :=
    hg.regular.continuousAt.tendsto.comp (continuous_fst.tendsto (x,v))
  have h₃ : ContinuousAt (fun z : E × E => fderiv ℝ ρ z.1) (x,v) :=
    hd.continuousAt.comp continuousAt_fst
  exact ((h₁.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
    (h₃.clm_apply ((h₂.clm_apply continuousAt_snd).clm_apply continuousAt_snd))

omit [FiniteDimensional ℝ E] in
theorem hessian_smul {ρ : E → ℝ} (y v : E) (t : ℝ) :
    hessian g ρ y (t • v) (t • v) = t^2 * hessian g ρ y v v := by
  simp only [hessian,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Fermi
end BoundaryArea.LC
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

theorem perpendicular {G : Form E} {n : E} (hg : Positive G) (hn : G n n = 1) (v : E) :
    G n (v - (G n v) • n) = 0 ∧
    G (v - (G n v) • n) (v - (G n v) • n) = G v v - (G n v)^2 ∧
    (G n v)^2 ≤ G v v := by
  have he : G (v - (G n v) • n) (v - (G n v) • n) = G v v - (G n v)^2 := by
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hn,hg.symm v n]
    ring
  refine ⟨by rw [map_sub,map_smul,smul_eq_mul,hn,mul_one,sub_self],he,sub_nonneg.mp ?_⟩
  rw [← he]
  by_cases h : v - G n v • n = 0
  · rw [h,map_zero]
  · exact (hg.pos _ h).le

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem wall_pair : fderiv ℝ d.depth x v = (spanNorm g h x)⁻¹ * h v := by
  rw [d.gradient.self_of_nhds.1,(d.on_wall.self_of_nhds d.wall).2,inward_pair d.metric.pos]

theorem wall_hessian (hb : ConvexWall g h x) (v : E) (hv : fderiv ℝ d.depth x v = 0) :
    hessian g d.depth x v v ≤ -g x v v := by
  rw [d.wall_pair] at hv
  have he := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (span_pos d.metric.pos d.hh).ne')
  rw [hessian,d.depth_linear he,zero_sub,d.wall_pair]
  exact neg_le_neg (hb _ he)

theorem tangent_upper (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, fderiv ℝ d.depth y v = 0 →
      hessian g d.depth y v v ≤ -k * g y v v := by
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ v : E, fderiv ℝ d.depth y v = 0 →
      0 ≤ -k * g y v v - hessian g d.depth y v v := by
    apply homogeneous_sign (Q:=fun y v => -k * g y v v - hessian g d.depth y v v)
      (P:=fun y v => fderiv ℝ d.depth y v)
    · intro v
      exact (continuousAt_const.mul (metric_cont d.metric v)).sub
        (hessian_cont d.metric d.depth_smooth v)
    · intro v
      have h₁ := (d.depth_smooth.fderiv_right (m:=1) (by norm_num)).continuousAt
      have hh : ContinuousAt (fun z : E × E => fderiv ℝ d.depth z.1) (x,v) :=
        h₁.tendsto.comp (continuous_fst.tendsto (x,v))
      exact hh.clm_apply continuousAt_snd
    · intro y v t
      rw [hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    · intro y v t
      rw [map_smul,smul_eq_mul]
    · intro v hn ht
      linarith [d.wall_hessian hb v ht,mul_pos (sub_pos.mpr hk) (d.metric.pos.pos v hn)]
  exact h₁.mono fun _ he v hv => sub_nonneg.mp (he v hv)

theorem upper (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, hessian g d.depth y v v ≤
      -k * (g y v v - (fderiv ℝ d.depth y v)^2) := by
  filter_upwards [d.tangent_upper hb hk,d.gradient,d.hessian_kill,d.metric.eventually,
    d.depth_smooth.eventually (by simp)] with y ht hn hz hg hd
  intro v
  obtain ⟨he,hq,_⟩ := perpendicular hg.pos hn.2 v
  have hu := ht (v - g y (d.normalField y) v • d.normalField y) (by rw [hn.1]; exact he)
  have h₀ (w : E) : hessian g d.depth y (d.normalField y) w = 0 :=
    (hessian_symm hg hd _ _).trans (hz w)
  rw [hessian_shift hz h₀,hq] at hu
  rw [hn.1]
  exact hu
end Tube

end Fermi
end BoundaryArea.LC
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

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem lower : ∃ B > 0, ∀ᶠ y in 𝓝 x, ∀ v, -B * g y v v ≤ hessian g d.depth y v v := by
  let R := fun v => -hessian g d.depth x v v / g x v v
  have hr : ContinuousOn R (sphere (0:E) 1) := by
    intro v hv
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    have h₀ : ContinuousAt (fun w : E => (x,w)) v := by fun_prop
    exact (((hessian_cont d.metric d.depth_smooth v).neg.div (metric_cont d.metric v)
      (d.metric.pos.pos v hn).ne').comp h₀).continuousWithinAt
  obtain ⟨A,hA⟩ := ((isCompact_sphere _ _).image_of_continuousOn hr).bddAbove
  let B := |A| + 1
  have hb : 0 < B := by unfold B;positivity
  refine ⟨B,hb,?_⟩
  have hu : ∀ᶠ y in 𝓝 x, ∀ v : E, (0:ℝ) = 0 → 0 ≤ hessian g d.depth y v v + B * g y v v := by
    apply homogeneous_sign (Q:=fun y v => hessian g d.depth y v v + B * g y v v)
      (P:=fun _ _ => 0)
    · intro v
      exact (hessian_cont d.metric d.depth_smooth v).add (continuousAt_const.mul (metric_cont d.metric v))
    · exact fun _ => continuousAt_const
    · intro y v t
      rw [hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    · intro y v t;exact (mul_zero t).symm
    · intro v hn _
      have hv := norm_pos_iff.mpr hn
      let w := ‖v‖⁻¹ • v
      have hw : w ∈ sphere (0:E) 1 := by
        unfold w
        rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
      have hw' : w ≠ 0 := by intro e; simp [e] at hw
      have ht : R w ≤ A := hA (mem_image_of_mem _ hw)
      have hh : R w < B := by unfold B;linarith [le_abs_self A]
      have hp := (div_lt_iff₀ (d.metric.pos.pos w hw')).mp hh
      have he : 0 < hessian g d.depth x w w + B * g x w w := by linarith
      have heq : ‖v‖ • w = v := smul_inv_smul₀ hv.ne' v
      have hpos := mul_pos (sq_pos_of_pos hv) he
      rw [← heq,hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      linarith only [hpos]
  filter_upwards [hu] with y hy
  intro v
  linarith [hy v rfl]

end Tube

end Fermi
end BoundaryArea.LC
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

omit [NormedSpace ℝ E] in
theorem strip {p : E × ℝ → Prop} (hp : ∀ᶠ w in 𝓝 (x,(0:ℝ)), p w) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ t : ℝ, |t| ≤ |w.2| → p (w.1,t) := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hp
  filter_upwards [ball_mem_nhds (x,(0:ℝ)) hr] with w hw
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hw
  intro t ht
  apply hb
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hw.1,ht.trans_lt hw.2⟩

theorem sign_along {F V : ℝ → ℝ} (he : F 0 = 0)
    (hp : ∀ s, |s| ≤ |t| → HasDerivAt F (V s) s ∧ 0 < V s) :
    (0 ≤ F t ↔ 0 ≤ t) ∧ (F t = 0 ↔ t = 0) := by
  have ha (a b : ℝ) (ha : -|t| ≤ a) (hb : b ≤ |t|) (hab : a < b) : F a < F b := by
    have hd (s : ℝ) (hs : s ∈ Icc a b) := hp s (abs_le.mpr ⟨ha.trans hs.1,hs.2.trans hb⟩)
    obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope F V hab
      (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (Ioo_subset_Icc_self hu)).1)
    have hv := (hd s (Ioo_subset_Icc_self hs)).2
    rw [heq] at hv
    rw [lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hv
    exact sub_pos.mp hv
  rcases lt_trichotomy t 0 with hn|hn|hn
  · have h₁ := ha t 0 (neg_abs_le t) (abs_nonneg t) hn
    rw [he] at h₁
    simp [hn.not_ge,h₁.not_ge,hn.ne,h₁.ne]
  · simp [hn,he]
  · have h₁ := ha 0 t (neg_nonpos.mpr (abs_nonneg _)) (le_abs_self _) hn
    rw [he] at h₁
    simp [hn.le,h₁.le,hn.ne',h₁.ne']

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem sign : ∀ᶠ y in 𝓝 x, (0 ≤ h y ↔ 0 ≤ d.depth y) ∧ (h y = 0 ↔ d.depth y = 0) := by
  have ht : ContinuousAt (fun w => h (partialD τ d.c w)) (x,(0:ℝ)) :=
    h.continuous.continuousAt.comp (partialD_smooth τ d.normal.self_of_nhds.smooth).continuousAt
  have hp : 0 < h (partialD τ d.c (x,0)) := by
    have hi : partialD τ d.c (x,0) = inward g h x := d.normal.self_of_nhds.speed
    rw [hi,inward_height d.metric.pos d.hh]
    exact span_pos d.metric.pos d.hh
  filter_upwards [d.right,d.limit.eventually (strip (d.normal.and
    (ht.eventually (eventually_gt_nhds hp))))] with y hy hw
  let F := fun t => h (d.c ((d.u y).1,t))
  let V := fun t => h (partialD τ d.c ((d.u y).1,t))
  have hs : d.c ((d.u y).1,0) = (d.u y).1 := (hw (d.u y).2 le_rfl).1.start
  have h₀ : F 0 = 0 := by unfold F; rw [hs,hy.2]
  have ha : h y = F (d.u y).2 := congrArg h hy.1.symm
  rw [ha]
  apply sign_along (V:=V) h₀
  intro t ht'
  obtain ⟨hn,hv⟩ := hw t ht'
  exact ⟨h.hasFDerivAt.comp_hasDerivAt _ (time_deriv (hn.smooth.differentiableAt (by norm_num))),hv⟩
end Tube

end Fermi
end BoundaryArea.LC
end
