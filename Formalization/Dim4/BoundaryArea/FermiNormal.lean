import BoundaryArea.SliceArea

/-! 度量对偶给出内单位法向。法向流的高斯恒等式，包括时间和任意横向参数。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

def up (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  ContinuousLinearMap.inverse (g x) h

def spanNorm (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  Real.sqrt (h (up g h x))

def inward (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  (spanNorm g h x)⁻¹ • up g h x

variable [FiniteDimensional ℝ E]

theorem up_eq (hg : Positive (g x)) : g x (up g h x) = h := by
  obtain ⟨e,he⟩ := hg.equiv
  unfold up
  rw [he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem up_pos (hg : Positive (g x)) (hh : h ≠ 0) : 0 < h (up g h x) := by
  have hu := up_eq (h:=h) hg
  have hn : up g h x ≠ 0 := by
    intro he;rw [he,map_zero] at hu;exact hh hu.symm
  have hp := hg.pos _ hn
  rwa [hu] at hp

theorem span_pos (hg : Positive (g x)) (hh : h ≠ 0) : 0 < spanNorm g h x :=
  Real.sqrt_pos.mpr (up_pos hg hh)

theorem inward_pair (hg : Positive (g x)) (v : E) :
    g x (inward g h x) v = (spanNorm g h x)⁻¹ * h v := by
  rw [inward,map_smul,up_eq hg,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem inward_height (hg : Positive (g x)) (hh : h ≠ 0) :
    h (inward g h x) = spanNorm g h x := by
  have hp := span_pos hg hh
  have he : (spanNorm g h x)^2 = h (up g h x) := Real.sq_sqrt (up_pos hg hh).le
  rw [inward,map_smul,smul_eq_mul,← he]
  field_simp

theorem unit (hg : Positive (g x)) (hh : h ≠ 0) :
    g x (inward g h x) (inward g h x) = 1 := by
  rw [inward_pair hg,inward_height hg hh,inv_mul_cancel₀ (span_pos hg hh).ne']

theorem inward_smooth (hg : MetricAt g x) (hh : h ≠ 0) :
    ContDiffAt ℝ 2 (inward g h) x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := hg.pos.equiv
  have ha : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hu : ContDiffAt ℝ 2 (up g h) x :=
    (ha.comp x hg.smooth).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ 2 (spanNorm g h) x :=
    (h.contDiff.contDiffAt.comp x hu).sqrt (up_pos hg.pos hh).ne'
  exact (hs.inv (span_pos hg.pos hh).ne').smul hu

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

abbrev timeDir (E : Type*) [Zero E] : E × ℝ := (0,1)
variable {c : E × ℝ → E} {w : E × ℝ}

theorem time_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hd : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t => f (w.1,t)) (partialD (timeDir E) f w) w.2 := by
  have hl : HasDerivAt (fun s : ℝ => (w.1,s)) (timeDir E) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' w.2)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq _ hl rfl

structure NormalAt (g : E → Form E) (h : E →L[ℝ] ℝ) (c : E × ℝ → E)
    (w : E × ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 c w
  metric : MetricAt g (c w)
  geo : nabla g c (timeDir E) (partialD (timeDir E) c) w = 0
  start : c (w.1,0) = w.1
  speed : partialD (timeDir E) c (w.1,0) = inward g h w.1

variable [FiniteDimensional ℝ E]

theorem normal_flow (hg : MetricAt g x) (hd : ContDiffAt ℝ 3 g x) (hh : h ≠ 0) :
    ∃ c : E × ℝ → E, ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w := by
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) hg.pos (by norm_num;exact hd) (inward g h x)
  let p := fun w : E × ℝ => ((w.1,inward g h w.1),w.2)
  let c := fun w => (Φ (p w)).1
  let V := fun w => (Φ (p w)).2
  have hi : ContDiffAt ℝ 2 (fun w : E × ℝ => inward g h w.1) (x,0) :=
    (inward_smooth hg hh).comp (x,(0:ℝ)) contDiffAt_fst
  have hp : ContDiffAt ℝ 2 p (x,0) :=
    (contDiffAt_fst.prodMk hi).prodMk contDiffAt_snd
  have hs : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ 2 c w ∧
      c (w.1,0) = w.1 ∧ V (w.1,0) = inward g h w.1 ∧
      partialD (timeDir E) c w = V w ∧ nabla g c (timeDir E) V w = 0 := by
    filter_upwards [hp.eventually (by simp),hp.continuousAt.eventually hΦ] with w ha hb
    have hc : ContDiffAt ℝ 2 c w := (hb.1.comp w ha).fst
    have hv : ContDiffAt ℝ 2 V w := (hb.1.comp w ha).snd
    have h₁ : partialD (timeDir E) c w = V w :=
      (time_deriv (hc.differentiableAt (by norm_num))).unique hb.2.2.1
    have h₂ : partialD (timeDir E) V w = -gamma g (c w) (V w) (V w) :=
      (time_deriv (hv.differentiableAt (by norm_num))).unique hb.2.2.2
    exact ⟨hc,congrArg Prod.fst hb.2.1,congrArg Prod.snd hb.2.1,h₁,by rw [nabla,h₂,h₁,neg_add_cancel]⟩
  have ht : Tendsto c (𝓝 (x,(0:ℝ))) (𝓝 x) := by
    have he : c (x,0) = x := hs.self_of_nhds.2.1
    simpa only [he] using hs.self_of_nhds.1.continuousAt.tendsto
  have ho : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  refine ⟨c,?_⟩
  filter_upwards [hs,ht.eventually hg.eventually,ho.eventually hs,eventually_eventually_nhds.mpr hs]
    with w hw hm h₀ hloc
  have he : partialD (timeDir E) c =ᶠ[𝓝 w] V := hloc.mono fun _ a => a.2.2.2.1
  exact ⟨hw.1,hm,by rw [nabla_local he g c,hw.2.2.2.2],hw.2.1,h₀.2.2.2.1.trans hw.2.2.1⟩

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

variable {c : E × ℝ → E} {w : E × ℝ}
local notation "τ" => timeDir E

omit [NormedSpace ℝ E] in
theorem slices_const {ι : Type*} {D : ι → E × ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (z.1,t)) 0 z.2) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ i, D i z = D i (z.1,0) := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds (x,(0:ℝ)) hr] with z hz
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  intro i
  have hd (s : ℝ) (hs : s ∈ ball (0:ℝ) r) : HasDerivAt (fun t => D i (z.1,t)) 0 s :=
    hb (z.1,s) (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hz.1,hs⟩) i
  apply (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero (f:=fun t => D i (z.1,t))
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) _ (show z.2 ∈ ball 0 r from hz.2)
      (mem_ball_self hr)
  intro s hs
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)]
  ext
  simp [← deriv_fderiv,(hd s hs).deriv]


variable [FiniteDimensional ℝ E]

theorem speed_one (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (hh : h ≠ 0) :
    pairing g c (partialD τ c) (partialD τ c) =ᶠ[𝓝 (x,(0:ℝ))] fun _ => 1 := by
  let V := partialD τ c
  let D := fun (_ : Unit) => pairing g c V V
  have hd : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (w.1,t)) 0 w.2 := by
    filter_upwards [hc] with w hw
    intro i
    have h₁ := hw.smooth.differentiableAt (by norm_num)
    have h₂ := (partialD_smooth τ hw.smooth).differentiableAt le_rfl
    have he := time_deriv (pairing_diff hw.metric h₁ h₂ h₂)
    rw [first_energy hw.metric h₁ h₂,hw.geo,map_zero,ContinuousLinearMap.zero_apply,zero_add] at he
    exact he
  have hm : MetricAt g x := by
    have he : c (x,0) = x := hc.self_of_nhds.start
    exact he ▸ hc.self_of_nhds.metric
  filter_upwards [slices_const hd,hc,(continuous_fst.tendsto (x,(0:ℝ))).eventually hm.eventually]
    with w hw hn hg
  change D () w = 1
  rw [hw ()]
  unfold D pairing V
  rw [hn.start,hn.speed,unit hg.pos hh]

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

variable {c : E × ℝ → E} {w : E × ℝ}
local notation "τ" => timeDir E

theorem start_diff (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (i : E × ℝ) :
    partialD i c (x,0) = i.1 + i.2 • inward g h x := by
  let l := ContinuousLinearMap.inl ℝ E ℝ
  have he : c ∘ l =ᶠ[𝓝 x] id := by
    filter_upwards [l.continuous.continuousAt.eventually hc] with z hz
    exact hz.start
  have hd := ((hc.self_of_nhds.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp x
    l.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hv : fderiv ℝ c (x,0) (l i.1) = i.1 :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) i.1
  have ha : l i.1 + i.2 • τ = i := by ext <;> simp [l,timeDir]
  have hb : fderiv ℝ c (x,0) τ = inward g h x := hc.self_of_nhds.speed
  unfold partialD
  conv => lhs;arg 2; rw [← ha]
  rw [map_add,map_smul,hv,hb]

variable [FiniteDimensional ℝ E]

theorem gauss (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (hh : h ≠ 0) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i : E × ℝ,
      g (c w) (partialD τ c w) (partialD i c w) =
        (spanNorm g h w.1)⁻¹ * h i.1 + i.2 := by
  let V := partialD τ c
  let D := fun i => pairing g c V (partialD i c)
  have hd : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (w.1,t)) 0 w.2 := by
    filter_upwards [hc,eventually_eventually_nhds.mpr (speed_one hc hh)] with w hw hs
    intro i
    have h₁ := hw.smooth.differentiableAt (by norm_num)
    have h₂ := (partialD_smooth τ hw.smooth).differentiableAt le_rfl
    have h₃ := (partialD_smooth i hw.smooth).differentiableAt le_rfl
    have h₄ : pairing g c (partialD τ c) (partialD τ c) =ᶠ[𝓝 w] fun _ => (1:ℝ) := hs
    have h₅ : partialD i (pairing g c (partialD τ c) (partialD τ c)) w = 0 := by
      rw [partialD,h₄.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]
    rw [first_energy hw.metric h₁ h₂] at h₅
    have he := time_deriv (pairing_diff hw.metric h₁ h₂ h₃)
    rw [pairing_rule hw.metric h₁ h₂ h₃,hw.geo,map_zero,ContinuousLinearMap.zero_apply,zero_add,
      exchange hw.metric hw.smooth τ i,hw.metric.pos.symm,
      show g (c w) (nabla g c i (partialD τ c) w) (partialD τ c w) = 0 by linarith] at he
    exact he
  have ho : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  filter_upwards [slices_const hd,ho.eventually (eventually_eventually_nhds.mpr hc),hc]
    with w hw hs hn
  intro i
  have hm : MetricAt g w.1 := by
    have h₀ : NormalAt g h c (w.1,0) := hs.self_of_nhds
    rw [← hn.start]
    exact h₀.metric
  change D i w = _
  rw [hw i]
  unfold D pairing V
  rw [hn.start,hn.speed,start_diff hs,map_add,map_smul,smul_eq_mul,unit hm.pos hh,mul_one,
    inward_pair hm.pos]

end Fermi
end BoundaryArea.LC
end
