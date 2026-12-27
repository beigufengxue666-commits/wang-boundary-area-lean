import BoundaryArea.FermiNormal

/-! 有符号深度与垂足。由法向坐标的逆映射证明梯度、协变 Hessian 与单位法向之间的恒等式。 -/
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

def split (h : E →L[ℝ] ℝ) (d : E) : E →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.id ℝ E) - h.smulRight d).prod h

theorem split_wall {d : E} (hx : h x = 0) : split h d x = (x,0) := by
  simp [split,hx]

theorem split_plane {d : E} (hd : h d = 1) (z : E) : h (split h d z).1 = 0 := by
  simp [split,map_sub,map_smul,hd]

theorem split_left {d : E} (hd : h d = 1) (hx : h x = 0) (t : ℝ) :
    split h d (x + t • d) = (x,t) := by
  simp [split,map_add,map_smul,hd,hx]

structure Tube (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) where
  c : E × ℝ → E
  u : E → E × ℝ
  hh : h ≠ 0
  wall : h x = 0
  center : u x = (x,0)
  normal : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w
  smooth : ContDiffAt ℝ 2 u x
  right : ∀ᶠ y in 𝓝 x, c (u y) = y ∧ h (u y).1 = 0
  left : ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → u (c w) = w

variable [FiniteDimensional ℝ E]

theorem tube (hg : MetricAt g x) (hs : ContDiffAt ℝ 3 g x) (hh : h ≠ 0) (hx : h x = 0) :
    Nonempty (Tube g h x) := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨c,hc⟩ := normal_flow hg hs hh
  let d := (spanNorm g h x)⁻¹ • inward g h x
  have hd : h d = 1 := by
    unfold d
    rw [map_smul,smul_eq_mul,
      inward_height hg.pos hh,inv_mul_cancel₀ (span_pos hg.pos hh).ne']
  let l := split h d
  let f := c ∘ l
  have hl : l x = (x,0) := split_wall hx
  have hf : f x = x := by rw [show f x = c (l x) from rfl,hl];exact hc.self_of_nhds.start
  have hc' : ContDiffAt ℝ 2 c (l x) := hl.symm ▸ hc.self_of_nhds.smooth
  have hf' : ContDiffAt ℝ 2 f x := hc'.comp x l.contDiff.contDiffAt
  let A := fderiv ℝ f x
  have ha (v : E) : A v = (l v).1 + h v • inward g h x := by
    have hf₁ := (hc'.differentiableAt (by norm_num)).hasFDerivAt.comp x l.hasFDerivAt
    change fderiv ℝ (c ∘ l) x v = _
    rw [hf₁.fderiv,ContinuousLinearMap.comp_apply,hl]
    exact start_diff hc (l v)
  have hi : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro v hv
    change A v = 0 at hv
    rw [ha] at hv
    have he := congrArg h hv
    rw [map_add,split_plane hd,map_smul,smul_eq_mul,inward_height hg.pos hh,map_zero,zero_add] at he
    have hz := (mul_eq_zero.mp he).resolve_right (span_pos hg.pos hh).ne'
    rw [show l v = (v,0) from split_wall hz,hz,zero_smul,add_zero] at hv
    exact hv
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt f (L : E →L[ℝ] E) x := (hf'.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let e := hf'.toOpenPartialHomeomorph f hA hn
  have he : x ∈ e.source := hf'.mem_toOpenPartialHomeomorph_source hA hn
  have hfx : e x = x := hf
  have hi' : ContDiffAt ℝ 2 e.symm (f x) := hf'.to_localInverse hA hn
  rw [hf] at hi'
  have hi₀ : e.symm x = x := (congrArg e.symm hfx.symm).trans (e.left_inv he)
  refine ⟨⟨c,l ∘ e.symm,hh,hx,by rw [Function.comp_apply,hi₀,hl],hc,
    l.contDiff.contDiffAt.comp _ hi',?_,?_⟩⟩
  · have htar : x ∈ e.target := hfx ▸ e.map_source he
    filter_upwards [e.open_target.mem_nhds htar] with y hy
    exact ⟨e.right_inv hy,split_plane hd _⟩
  · let R := fun w : E × ℝ => w.1 + w.2 • d
    have hR : ContinuousAt R (x,0) := by unfold R;fun_prop
    have hr : R (x,0) = x := by simp [R]
    filter_upwards [hR.eventually (e.open_source.eventually_mem (hr.symm ▸ he : R (x,0) ∈ e.source))]
      with w hw
    intro hw₀
    have heq : l (R w) = w := split_left hd hw₀ _
    have hw' : c w = e (R w) := congrArg c heq.symm
    rw [Function.comp_apply,hw',e.left_inv hw,heq]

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

def depth (y : E) := (d.u y).2
def foot (y : E) := (d.u y).1
def normalField (y : E) := partialD τ d.c (d.u y)

theorem depth_center : d.depth x = 0 := by rw [depth,d.center]
theorem foot_center : d.foot x = x := by rw [foot,d.center]

theorem limit : Tendsto d.u (𝓝 x) (𝓝 (x,(0:ℝ))) := by
  simpa only [d.center] using d.smooth.continuousAt.tendsto

theorem depth_smooth : ContDiffAt ℝ 2 d.depth x := d.smooth.snd
theorem foot_smooth : ContDiffAt ℝ 2 d.foot x := d.smooth.fst
theorem field_smooth : ContDiffAt ℝ 1 d.normalField x := by
  have ha : ContDiffAt ℝ 2 d.c (d.u x) := by rw [d.center]; exact d.normal.self_of_nhds.smooth
  exact (partialD_smooth τ ha).comp _ (d.smooth.of_le (by norm_num))

include d in
theorem metric : MetricAt g x := by
  have ha : d.c (x,0) = x := d.normal.self_of_nhds.start
  exact ha ▸ d.normal.self_of_nhds.metric

theorem on_wall : ∀ᶠ y in 𝓝 x, h y = 0 → d.u y = (y,0) ∧
    d.normalField y = inward g h y := by
  have he : ContinuousAt (fun y : E => (y,(0:ℝ))) x := by fun_prop
  filter_upwards [he.eventually d.left,he.eventually d.normal] with y hy hn
  intro hw
  have heq : d.u y = (y,0) := (congrArg d.u hn.start.symm).trans (hy hw)
  exact ⟨heq,by rw [normalField,heq];exact hn.speed⟩

theorem inverse_diff : ∀ᶠ y in 𝓝 x, ∀ v : E,
    partialD (partialD v d.u y) d.c (d.u y) = v ∧
    h (partialD v d.u y).1 = 0 ∧
    fderiv ℝ d.depth y v = (partialD v d.u y).2 ∧
    fderiv ℝ d.foot y v = (partialD v d.u y).1 := by
  filter_upwards [d.limit.eventually d.normal,d.smooth.eventually (by simp),
    eventually_eventually_nhds.mpr d.right] with y hn hu hr
  have he : d.c ∘ d.u =ᶠ[𝓝 y] id := hr.mono fun _ a => a.1
  have hp : (fun z => h (d.u z).1) =ᶠ[𝓝 y] fun _ => 0 := hr.mono fun _ a => a.2
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hi := ((hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp y hd).congr_of_eventuallyEq he.symm
  have hj := (h.hasFDerivAt.comp y hd.fst).congr_of_eventuallyEq hp.symm
  intro v
  refine ⟨DFunLike.congr_fun (hi.unique (hasFDerivAt_id (𝕜:=ℝ) y)) v,
    DFunLike.congr_fun (hj.unique (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y)) v,?_,?_⟩
  · exact DFunLike.congr_fun hd.snd.fderiv v
  · exact DFunLike.congr_fun hd.fst.fderiv v

variable [FiniteDimensional ℝ E]

theorem gradient : ∀ᶠ y in 𝓝 x, fderiv ℝ d.depth y = g y (d.normalField y) ∧
    g y (d.normalField y) (d.normalField y) = 1 := by
  filter_upwards [d.inverse_diff,d.right,d.limit.eventually (gauss d.normal d.hh),
    d.limit.eventually (speed_one d.normal d.hh)] with y hy hr hg hs
  constructor
  · ext v
    have he := hg (partialD v d.u y)
    rw [hr.1,(hy v).1,(hy v).2.1,mul_zero,zero_add] at he
    exact (hy v).2.2.1.trans he.symm
  · unfold pairing at hs
    rw [hr.1] at hs
    exact hs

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

theorem foot_kill : ∀ᶠ y in 𝓝 x, fderiv ℝ d.foot y (d.normalField y) = 0 := by
  filter_upwards [d.foot_smooth.eventually (by simp),d.limit.eventually d.normal,d.right,
    d.limit.eventually (eventually_eventually_nhds.mpr d.left)] with y hf hn hr he
  have ht : ContinuousAt (fun t : ℝ => ((d.u y).1,t)) (d.u y).2 := by fun_prop
  have hF : (fun t => d.foot (d.c ((d.u y).1,t))) =ᶠ[𝓝 (d.u y).2] fun _ => (d.u y).1 := by
    filter_upwards [ht.eventually he] with t h₁
    rw [foot,h₁ hr.2]
  have hd := time_deriv (hn.smooth.differentiableAt (by norm_num))
  have h₂ := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ hd hr.1.symm
  exact h₂.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hF)

theorem depth_linear {v : E} (hv : h v = 0) :
    fderiv ℝ (fderiv ℝ d.depth) x v v = 0 := by
  let l := fun t : ℝ => x + t • v
  have he : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hl : l 0 = x := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by simpa only [hl] using he.continuousAt.tendsto
  have hf : d.depth ∘ l =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [ht.eventually d.on_wall] with t hw
    have hz : h (l t) = 0 := by simp [l,d.wall,map_add,map_smul,hv]
    exact congrArg Prod.snd (hw hz).1
  have hg : (fun t => fderiv ℝ d.depth (l t) v) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [ht.eventually (d.depth_smooth.eventually (by simp)),
      eventually_eventually_nhds.mpr hf] with t hs hu
    have hp : HasDerivAt l v t := by
      simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hp).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq hu)
  have ha := (d.depth_smooth.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hb := (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).comp_hasDerivAt_of_eq 0 he hl.symm
  simpa using hb.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hg)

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

def hessian (g : E → Form E) (ρ : E → ℝ) (y v w : E) :=
  fderiv ℝ (fderiv ℝ ρ) y v w - fderiv ℝ ρ y (gamma g y v w)

theorem hessian_symm {ρ : E → ℝ} (hg : MetricAt g y) (hd : ContDiffAt ℝ 2 ρ y)
    (v w : E) : hessian g ρ y v w = hessian g ρ y w v := by
  rw [hessian,hessian,hg.symm,hd.isSymmSndFDerivAt (by simp) v w]

theorem hessian_shift {ρ : E → ℝ} {n : E}
    (he : ∀ u, hessian g ρ y u n = 0) (hs : ∀ u, hessian g ρ y n u = 0)
    (b : ℝ) (v : E) :
    hessian g ρ y (v - b • n) (v - b • n) = hessian g ρ y v v := by
  calc
    _ = hessian g ρ y (v - b • n) v - b * hessian g ρ y (v - b • n) n := by
      simp only [hessian,map_sub,map_smul,smul_eq_mul];ring
    _ = hessian g ρ y v v - b * hessian g ρ y n v := by
      rw [he,mul_zero,sub_zero]
      simp only [hessian,map_sub,map_smul,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul];ring
    _ = _ := by rw [hs,mul_zero,sub_zero]

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem hessian_field : ∀ᶠ y in 𝓝 x, ∀ v w : E,
    hessian g d.depth y v w = g y (nabla g id v d.normalField y) w := by
  filter_upwards [d.metric.eventually,d.field_smooth.eventually (by simp),
    d.depth_smooth.eventually (by simp),eventually_eventually_nhds.mpr d.gradient] with y hm hn hd he
  intro v w
  have hf := (hd.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have ha : (fun z => fderiv ℝ d.depth z w) =ᶠ[𝓝 y] pairing g id d.normalField (fun _ => w) :=
    he.mono fun z hz => DFunLike.congr_fun hz.1 w
  have hb : fderiv ℝ (fderiv ℝ d.depth) y v w =
      partialD v (pairing g id d.normalField (fun _ => w)) y := by
    rw [partialD,← ha.fderiv_eq]
    have h₁ := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv
    simpa using DFunLike.congr_fun h₁.symm v
  have hs : MetricAt g (id y) := hm
  have hi : nabla g id v (fun _ => w) y = gamma g y v w := by
    simp [nabla,partialD]
  rw [hessian,hb,pairing_rule hs differentiableAt_id (hn.differentiableAt le_rfl) (differentiableAt_const w),
    hi,he.self_of_nhds.1]
  exact add_sub_cancel_right _ _

theorem hessian_kill : ∀ᶠ y in 𝓝 x, ∀ v : E, hessian g d.depth y v (d.normalField y) = 0 := by
  filter_upwards [d.metric.eventually,d.field_smooth.eventually (by simp),d.hessian_field,
    eventually_eventually_nhds.mpr d.gradient] with y hm hn hf he
  intro v
  have ha : pairing g id d.normalField d.normalField =ᶠ[𝓝 y] fun _ => 1 :=
    he.mono fun _ h₁ => h₁.2
  have hb : partialD v (pairing g id d.normalField d.normalField) y = 0 := by
    rw [partialD,ha.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  have hs : MetricAt g (id y) := hm
  rw [first_energy hs differentiableAt_id (hn.differentiableAt le_rfl)] at hb
  rw [hf]
  exact (add_self_eq_zero.mp hb)
end Tube

end Fermi
end BoundaryArea.LC
end
