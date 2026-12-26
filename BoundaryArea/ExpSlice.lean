import BoundaryArea.TimeScaling
import BoundaryArea.LaunchMatrix

/-! 在零速度附近取统一的小时间截面。唯一性把截面与任意速度附近的短时流对应起来。 -/
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}
    {U : Set (E × E)}


structure ExpGerm (g : E → Form E) (x : E) (f : E → E) : Prop where
  origin : f 0 = x
  agrees : ∀ {v : E} {Φ : (E × E) × ℝ → E × E},
    (∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z) →
    ∀ᶠ z in 𝓝 (v,(0:ℝ)), f (z.2 • z.1) = track Φ x z.1 z.2

theorem exp_from_section {f : E → E} {K : ℝ≥0}
    (hu : U ∈ 𝓝 (x,(0:E))) (hl : LipschitzOnWith K (spray g) U)
    (hs : ∀ᶠ w in 𝓝 (0:E), ∃ p : ℝ → E × E, SegmentSolution g U x w p ∧ (p 1).1 = f w) :
    ExpGerm g x f := by
  constructor
  · obtain ⟨p,hp,he⟩ := hs.self_of_nhds
    have hq : SegmentSolution g U x 0 (fun _ => (x,0)) := by
      refine ⟨rfl,fun t _ => ?_,fun _ _ => mem_of_mem_nhds hu⟩
      simpa [spray] using hasDerivAt_const t (x,(0:E))
    exact he.symm.trans (congrArg Prod.fst (hp.unique hq hl (right_mem_Icc.mpr zero_le_one)))
  · intro v Φ h
    have ht : Tendsto (fun z : E × ℝ => z.2 • z.1) (𝓝 (v,0)) (𝓝 (0:E)) := by
      simpa using (show Continuous (fun z : E × ℝ => z.2 • z.1) from
        continuous_snd.smul continuous_fst).tendsto (v,0)
    filter_upwards [ht.eventually hs,rephase_near hu h] with z hz hr
    obtain ⟨p,hp,he⟩ := hz
    have hh := congrArg Prod.fst (hp.unique hr hl (right_mem_Icc.mpr zero_le_one))
    rw [← he]
    simpa only [rephase,mul_one,track] using hh

theorem exp_slice {n : WithTop ℕ∞} (hn : 1 ≤ n) {K : ℝ≥0}
    (hu : U ∈ 𝓝 (x,(0:E))) (hl : LipschitzOnWith K (spray g) U)
    (h : ∀ᶠ z in 𝓝 ((x,(0:E)),(0:ℝ)), ContDiffAt ℝ n Φ z ∧ Runs g Φ z) :
    ∃ f, ExpGerm g x f ∧ ContDiffAt ℝ n f 0 := by
  have hd := rephase_near hu (h.mono fun _ hz => And.intro (hz.1.of_le hn) hz.2)
  have ht : Tendsto (fun z : E × ℝ => ((x,z.1),z.2)) (𝓝 (0,0)) (𝓝 ((x,(0:E)),(0:ℝ))) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd |>.tendsto _
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and (ht.eventually h))
  let τ := r/2
  have hτ : 0 < τ := half_pos hr
  let R := fun w : E => (τ⁻¹ • w,τ)
  have hm : R 0 ∈ Metric.ball ((0:E),(0:ℝ)) r := by
    simp only [R,smul_zero,Metric.mem_ball,Prod.dist_eq,dist_self,dist_zero_right,
      Real.norm_eq_abs,abs_of_pos hτ,max_lt_iff]
    exact ⟨hr,half_lt_self hr⟩
  have hc : ContDiffAt ℝ n R 0 := (contDiffAt_const.smul contDiffAt_id).prodMk contDiffAt_const
  let f := fun w => track Φ x (τ⁻¹ • w) τ
  refine ⟨f,exp_from_section hu hl ?_,?_⟩
  · filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm)] with w hw
    have hp := (hb (R w) hw).1
    change SegmentSolution g U x (τ • τ⁻¹ • w) (rephase Φ x (τ⁻¹ • w) τ) at hp
    rw [smul_inv_smul₀ hτ.ne'] at hp
    exact ⟨_,hp,by simp only [rephase,mul_one,f,track]⟩
  · have hc' : ContDiffAt ℝ n (fun w => ((x,(R w).1),(R w).2)) 0 :=
      (contDiffAt_const.prodMk hc.fst).prodMk hc.snd
    exact (((hb (R 0) hm).2.1).comp 0 hc').fst

end BoundaryArea.LC
