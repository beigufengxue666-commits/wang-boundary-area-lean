import BoundaryArea.GeoDependence

/-! 重新参数化到固定区间，同时缩放速度。用常微分方程唯一性比较两个时间尺度。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}
    {U : Set (E × E)}


def rephase (Φ : (E × E) × ℝ → E × E) (x v : E) (r t : ℝ) :=
  ((Φ ((x,v),r*t)).1,r • (Φ ((x,v),r*t)).2)

theorem rephase_deriv {r t : ℝ} (h : Runs g Φ ((x,v),r*t)) :
    HasDerivAt (rephase Φ x v r) (spray g (rephase Φ x v r t)) t := by
  have hd : HasDerivAt (fun s : ℝ => r*s) r t := by simpa using (hasDerivAt_id' t).const_mul r
  have he := (h.2.1.scomp t hd).prodMk ((h.2.2.scomp t hd).const_smul r)
  simpa only [rephase,spray,map_smul,ContinuousLinearMap.smul_apply,smul_neg,Function.comp_def] using he

structure SegmentSolution (g : E → Form E) (U : Set (E × E))
    (x v : E) (p : ℝ → E × E) : Prop where
  start : p 0 = (x,v)
  equation : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt p (spray g (p t)) t
  stays : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ U

theorem SegmentSolution.unique {p q : ℝ → E × E} (hp : SegmentSolution g U x v p)
    (hq : SegmentSolution g U x v q) {K : ℝ≥0} (hl : LipschitzOnWith K (spray g) U) :
    EqOn p q (Icc (0:ℝ) 1) := by
  have hv : ∀ t ∈ Ico (0:ℝ) 1, LipschitzOnWith K (spray g) U := fun _ _ => hl
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => spray g) (s:=fun _ => U) hv
    (fun t ht => (hp.equation t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hp.equation t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hp.stays t (Ico_subset_Icc_self ht)) (fun t ht => (hq.equation t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hq.equation t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hq.stays t (Ico_subset_Icc_self ht)) (hp.start.trans hq.start.symm)

theorem rephase_near (hu : U ∈ 𝓝 (x,(0:E)))
    (h : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z) :
    ∀ᶠ z in 𝓝 (v,(0:ℝ)), SegmentSolution g U x (z.2 • z.1) (rephase Φ x z.1 z.2) := by
  have hx : Φ ((x,v),0) = (x,v) := h.self_of_nhds.2.1
  have he : ∀ᶠ z in 𝓝 (v,(0:ℝ)), ∀ s : IVP.Time, Runs g Φ ((x,z.1),z.2*(s:ℝ)) ∧
      rephase Φ x z.1 z.2 s ∈ U := by
    apply IVP.path_all
    intro s
    let R := fun z : (E × ℝ) × IVP.Time => ((x,z.1.1),z.1.2*(z.2:ℝ))
    have hr : Tendsto R (𝓝 ((v,0),s)) (𝓝 ((x,v),0)) := by
      simpa [R] using (show Continuous R from
        (continuous_const.prodMk continuous_fst.fst).prodMk
          (continuous_fst.snd.mul (continuous_subtype_val.comp continuous_snd))).tendsto ((v,0),s)
    have hm : Tendsto (fun z : (E × ℝ) × IVP.Time => rephase Φ x z.1.1 z.1.2 z.2)
        (𝓝 ((v,0),s)) (𝓝 (x,(0:E))) := by
      have h₀ : Tendsto (fun z : (E × ℝ) × IVP.Time => z.1.2)
          (𝓝 ((v,0),s)) (𝓝 (0:ℝ)) := continuous_fst.snd.tendsto _
      have h₁ : Tendsto (fun z => (Φ (R z)).1) (𝓝 ((v,0),s)) (𝓝 x) := by
        simpa only [hx] using h.self_of_nhds.1.continuousAt.fst.tendsto.comp hr
      have h₂ : Tendsto (fun z => (Φ (R z)).2) (𝓝 ((v,0),s)) (𝓝 v) := by
        simpa only [hx] using h.self_of_nhds.1.continuousAt.snd.tendsto.comp hr
      simpa only [zero_smul] using h₁.prodMk_nhds (h₀.smul h₂)
    filter_upwards [hr.eventually h,hm hu] with z hz hu'
    exact ⟨hz.2,hu'⟩
  filter_upwards [he] with z hz
  have h₀ := (hz ⟨0,left_mem_Icc.mpr zero_le_one⟩).1.1
  change Φ ((x,z.1),0) = (x,z.1) at h₀
  exact ⟨by simp [rephase,h₀],fun t ht => rephase_deriv (hz ⟨t,ht⟩).1,fun t ht => (hz ⟨t,ht⟩).2⟩

end BoundaryArea.LC
