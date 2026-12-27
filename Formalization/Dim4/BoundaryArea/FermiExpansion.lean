import BoundaryArea.FermiHessian

/-! 沿法向流的切向收缩率与垂足映射的扩张率。 -/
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

theorem path_limit : Tendsto d.c (𝓝 (x,(0:ℝ))) (𝓝 x) := by
  have he : d.c (x,0) = x := d.normal.self_of_nhds.start
  simpa only [he] using d.normal.self_of_nhds.smooth.continuousAt.tendsto

theorem field_change : ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → ∀ i : E × ℝ, h i.1 = 0 →
    nabla g d.c i (partialD τ d.c) w =
      nabla g id (partialD i d.c w) d.normalField (d.c w) := by
  filter_upwards [eventually_eventually_nhds.mpr d.left,d.normal,
    d.path_limit.eventually (d.field_smooth.eventually (by simp))] with w hl hn hm
  intro hw i hi
  let l := fun t : ℝ => w + t • i
  have he : HasDerivAt l i 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const i).const_add w
  have h₀ : l 0 = w := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 w) := by simpa only [h₀] using he.continuousAt.tendsto
  have hu : (fun t => d.normalField (d.c (l t))) =ᶠ[𝓝 0] (fun t => partialD τ d.c (l t)) := by
    filter_upwards [ht.eventually hl] with t ha
    have hb : h (l t).1 = 0 := by simp [l,map_add,map_smul,hw,hi]
    rw [normalField,ha hb]
  have hd := (hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he h₀.symm
  have hj := ((partialD_smooth τ hn.smooth).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 he h₀.symm
  have hf := (hm.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (congrArg d.c h₀.symm)
  have hdiff : partialD i (partialD τ d.c) w =
      partialD (partialD i d.c w) d.normalField (d.c w) :=
    hj.unique (hf.congr_of_eventuallyEq hu.symm)
  have hn' : d.normalField (d.c w) = partialD τ d.c w := by
    rw [normalField,hl.self_of_nhds hw]
  rw [nabla,nabla,hdiff,hn']
  simp [partialD]

def energy (v : E) := pairing g d.c (partialD (v,(0:ℝ)) d.c) (partialD (v,(0:ℝ)) d.c)

variable [FiniteDimensional ℝ E]

theorem energy_diff (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → ∀ v : E, h v = 0 →
      0 ≤ d.energy v w ∧ ∃ a, HasDerivAt (fun t => d.energy v (w.1,t)) a w.2 ∧
        a ≤ -2*k*d.energy v w := by
  filter_upwards [d.normal,d.path_limit.eventually d.hessian_field,
    d.path_limit.eventually (d.tangent_upper hb hk),d.field_change,
    d.path_limit.eventually d.gradient,gauss d.normal d.hh,d.left] with w hn hh ht hf hg ha hl
  intro hw v hv
  let i := (v,(0:ℝ))
  let V := partialD i d.c
  have hp : 0 ≤ g (d.c w) (V w) (V w) := by
    by_cases he : V w = 0
    · rw [he,map_zero]
    · exact (hn.metric.pos.pos _ he).le
  have hd := hn.smooth.differentiableAt (by norm_num)
  have hV := (partialD_smooth i hn.smooth).differentiableAt le_rfl
  refine ⟨hp,_,time_deriv (pairing_diff hn.metric hd hV hV),?_⟩
  have hi : fderiv ℝ d.depth (d.c w) (V w) = 0 := by
    rw [hg.1,normalField,hl hw,ha]
    simp [i,hv]
  unfold energy
  rw [first_energy hn.metric hd hV,exchange hn.metric hn.smooth τ i,hf hw i hv,← hh]
  change hessian g d.depth (d.c w) (V w) (V w) + hessian g d.depth (d.c w) (V w) (V w) ≤
    -2*k*g (d.c w) (V w) (V w)
  linarith only [ht _ hi]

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

theorem shrinking {F : ℝ → ℝ} {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hd : ∀ t ∈ Icc 0 r, 0 ≤ F t ∧ ∃ a, HasDerivAt F a t ∧ a ≤ -2*k*F t) :
    (1+k*r)^2 * F r ≤ F 0 := by
  rcases hr.eq_or_lt with e|hr
  · simp [← e]
  let H := fun t => (1+k*t)^2 * F t
  have hh (t) (ht : t ∈ Icc 0 r) : HasDerivAt H (deriv H t) t ∧ deriv H t ≤ 0 := by
    obtain ⟨hf,a,ha,hb⟩ := hd t ht
    have hg : HasDerivAt (fun s => 1+k*s) k t := by
      simpa using ((hasDerivAt_id' t).const_mul k).const_add (1:ℝ)
    have he := (hg.pow 2).mul ha
    have ht₀ := ht.1
    refine ⟨he.differentiableAt.hasDerivAt,?_⟩
    change deriv ((fun s => 1+k*s)^2 * F) t ≤ 0
    rw [he.deriv]
    norm_num [Pi.pow_apply]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (1+k*t)),
      show 0 ≤ 2*k^2*t*(1+k*t)*F t by positivity]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope H (deriv H) hr
    (fun s hs => (hh s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hh s (Ioo_subset_Icc_self hs)).1)
  have hu := (hh t (Ioo_subset_Icc_self ht)).2
  rw [he,sub_zero,div_le_iff₀ hr,zero_mul] at hu
  simpa [H] using (sub_nonpos.mp hu)

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem contraction (hb : ConvexWall g h x) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → 0 ≤ w.2 → ∀ v : E, h v = 0 →
      (1+k*w.2)^2 * d.energy v w ≤ g w.1 v v := by
  have he : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  filter_upwards [strip (d.energy_diff hb hk.2),he.eventually (eventually_eventually_nhds.mpr d.normal)]
    with w hw hn
  intro hx hr v hv
  have h₀ : d.energy v (w.1,0) = g w.1 v v := by
    have hs : d.c (w.1,0) = w.1 := hn.self_of_nhds.start
    have hh : partialD (v,(0:ℝ)) d.c (w.1,0) = v := by rw [start_diff hn];simp
    rw [energy,pairing,hs,hh]
  rw [← h₀]
  apply shrinking (F:=fun t => d.energy v (w.1,t)) hr hk.1.le
  intro t ht
  exact hw t (by rw [abs_of_nonneg ht.1,abs_of_nonneg hr];exact ht.2) hx v hv

theorem expansion (hb : ConvexWall g h x) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, 0 ≤ d.depth y → ∀ v : E, fderiv ℝ d.depth y v = 0 →
      (1+k*d.depth y)^2 * g y v v ≤
        g (d.foot y) (fderiv ℝ d.foot y v) (fderiv ℝ d.foot y v) := by
  filter_upwards [d.limit.eventually (d.contraction hb hk),d.right,d.inverse_diff] with y hy he hd
  intro hr v hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd v
  have hi : ((partialD v d.u y).1,(0:ℝ)) = partialD v d.u y :=
    Prod.ext rfl (hv.symm.trans h₃)
  have hw := hy he.2 hr _ h₂
  rw [energy,pairing,hi,h₁,he.1] at hw
  rw [h₄]
  exact hw

end Tube

end Fermi
end BoundaryArea.LC
end
