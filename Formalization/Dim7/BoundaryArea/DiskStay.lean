import BoundaryArea.StrictStart
import BoundaryArea.NormalDisk

/-! 严格凸边界的切向条件传给所有足够短的径向线。 -/
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {f : E → E}

variable [FiniteDimensional ℝ E] {h : E →L[ℝ] ℝ}

def Bent (g : E → Form E) (h : E →L[ℝ] ℝ) (y : E) : Prop :=
  ∀ u, u ≠ 0 → h u = 0 → 0 < h (gamma g y u u)

theorem Bent.near (hb : Bent g h x) (hg : MetricAt g x) :
    ∀ᶠ y in 𝓝 x, Bent g h y := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0:E) 1, h v ≠ 0 ∨ 0 < h (gamma g y v v) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    by_cases ht : h v = 0
    · have hγ : ContinuousAt (fun z : E × E => gamma g z.1) (x,v) :=
        hg.regular.continuousAt.tendsto.comp (continuous_fst.tendsto (x,v))
      have hc : ContinuousAt (fun z : E × E => h (gamma g z.1 z.2 z.2)) (x,v) :=
        h.continuous.continuousAt.comp
          ((hγ.clm_apply continuousAt_snd).clm_apply
            continuousAt_snd)
      exact (hc.eventually (eventually_gt_nhds (hb v hn ht))).mono fun _ hz => Or.inr hz
    · exact (((h.continuous.comp continuous_snd : Continuous (fun z : E × E => h z.2)).continuousAt
        (x:=(x,v))).eventually_ne ht).mono fun _ hz => Or.inl hz
  filter_upwards [hh] with y hy
  intro v hv ht
  have hn := norm_pos_iff.mpr hv
  have he := hy (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])
  have ha := he.resolve_left (by simp [ht])
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at ha
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ha (by positivity)) (by positivity)

namespace NormalDisk
variable (d : NormalDisk g x)

theorem begins (v : E) :
    radial d.e v 0 = x ∧ radialV d.e v 0 = v := by
  have hd := d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
  simp [radial,radialV,d.germ.origin,hd.fderiv]

omit [FiniteDimensional ℝ E] in
theorem in_neighborhood {P : E → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ v in 𝓝 (0:E), ∀ t ∈ Icc (0:ℝ) 1, P (radial d.e v t) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have hs : Tendsto (fun z : E × ℝ => z.2 • z.1) (𝓝 (0,t)) (𝓝 (0:E)) := by
    simpa using (show Continuous (fun z : E × ℝ => z.2 • z.1) from
      continuous_snd.smul continuous_fst).tendsto (0,t)
  have ht : Tendsto d.e (𝓝 0) (𝓝 x) := by
    simpa only [d.germ.origin] using d.smooth.continuousAt.tendsto
  exact (ht.comp hs).eventually hp

theorem stay (hb : Bent g h x) (hx : h x = 0) :
    ∀ᶠ v in 𝓝 (0:E), v ≠ 0 → 0 ≤ h (d.e v) →
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ h (radial d.e v t)) ∧ 0 < h v := by
  have hh : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [hh,d.in_neighborhood (hb.near d.metric)] with v hv ht
  intro hn he
  let c := radial d.e v
  let u := radialV d.e v
  have hs : ∀ t ∈ Icc (0:ℝ) 1, u t ≠ 0 := by
    intro t h₀ hz
    have hp := (d.metric.pos.pos v hn).trans_eq (hv.speed d.germ d.metric h₀).symm
    change 0 < g (c t) (u t) (u t) at hp
    simp [hz] at hp
  have ha : ∀ t ∈ Icc (0:ℝ) 1, h (u t) = 0 → h (-gamma g (c t) (u t) (u t)) < 0 := by
    intro t h₀ h₁
    rw [map_neg,neg_lt_zero]
    exact ht t h₀ _ (hs t h₀) h₁
  have hp := start_positive (H:=fun t => h (c t)) (V:=fun t => h (u t))
    (by dsimp only; rw [show c 0 = x from (d.begins v).1,hx])
    (by simpa only [c,radial,one_smul] using he)
    (fun t h₀ => h.hasFDerivAt.comp_hasDerivAt t (hv t h₀).2.2.1)
    (fun t h₀ => h.hasFDerivAt.comp_hasDerivAt t (hv t h₀).2.2.2) ha
  dsimp only at hp
  rw [show u 0 = v from (d.begins v).2] at hp
  exact hp

end NormalDisk
end BoundaryArea.LC
