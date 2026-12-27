import BoundaryArea.PathUniform

/-! 选取同一支局部连续流，连同全部重参数化曲线。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {f : E → E} {x : E} {Φ : E × ℝ → E}

structure Orbit (f : E → E) (x : E) (Φ : E × ℝ → E) : Prop where
  continuous : ContinuousAt Φ (x,0)
  solve : ∀ᶠ z in 𝓝 (x,(0:ℝ)), Φ (z.1,0) = z.1 ∧
    HasDerivAt (fun t => Φ (z.1,t)) (f (Φ z)) z.2

open Metric in
theorem choose_orbit [CompleteSpace E] (h : ContDiffAt ℝ 1 f x) :
    ∃ Φ, Orbit f x Φ := by
  obtain ⟨ε,hε,_,r,_,_,hr,H⟩ := IsPicardLindelof.of_contDiffAt_one h 0
  obtain ⟨Φ,hΦ,hc⟩ := H.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hp : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hu := closedBall_mem_nhds x (show 0 < (r:ℝ) from hr)
  refine ⟨Φ,hc.continuousAt (prod_mem_nhds hu (Icc_mem_nhds hp.1 hp.2)),?_⟩
  filter_upwards [prod_mem_nhds hu (Ioo_mem_nhds hp.1 hp.2)] with z hz
  obtain ⟨hi,hd⟩ := hΦ z.1 hz.1
  exact ⟨hi,(hd _ (Ioo_subset_Icc_self hz.2)).hasDerivAt (Icc_mem_nhds hz.2.1 hz.2.2)⟩

def rescale (Φ : E × ℝ → E) (z : E × ℝ) (s : ℝ) := Φ (z.1,z.2*s)
def curve (Φ : E × ℝ → E) (z : E × ℝ) : Arc E := pack fun s => rescale Φ z s

structure Scaled (f : E → E) (Φ : E × ℝ → E) (z : E × ℝ) : Prop where
  start : rescale Φ z 0 = z.1
  diff : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (rescale Φ z) (z.2 • f (rescale Φ z s)) s
  cont : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt f (rescale Φ z s)

theorem Orbit.scaled (h : Orbit f x Φ) (hf : ContDiffAt ℝ 1 f x) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), Scaled f Φ z := by
  have hx : Φ (x,0) = x := h.solve.self_of_nhds.1
  have hc : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContinuousAt f (Φ z) := by
    apply h.continuous.tendsto.eventually
    rw [hx]
    exact (hf.eventually (by simp)).mono fun _ hh => hh.continuousAt
  have ht : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ s : Time,
      HasDerivAt (rescale Φ z) (z.2 • f (rescale Φ z s)) s ∧
      ContinuousAt f (rescale Φ z s) := by
    apply path_all
    intro s
    have ht : Tendsto (fun z : (E × ℝ) × Time => (z.1.1,z.1.2*(z.2:ℝ)))
        (𝓝 ((x,0),s)) (𝓝 (x,0)) := by
      simpa using ((continuous_fst.fst.prodMk (continuous_fst.snd.mul
        (continuous_subtype_val.comp continuous_snd))) :
          Continuous (fun z : (E × ℝ) × Time => (z.1.1,z.1.2*(z.2:ℝ)))).tendsto ((x,0),s)
    filter_upwards [ht.eventually (h.solve.and hc)] with z hz
    have hd : HasDerivAt (fun r : ℝ => z.1.2*r) z.1.2 (z.2:ℝ) := by
      simpa using (hasDerivAt_id' (z.2:ℝ)).const_mul z.1.2
    exact ⟨hz.1.2.scomp (z.2:ℝ) hd,hz.2⟩
  filter_upwards [h.solve,ht] with z hz hs
  exact ⟨by simpa [rescale] using hz.1,fun r hr => (hs ⟨r,hr⟩).1,
    fun r hr => (hs ⟨r,hr⟩).2⟩

theorem Scaled.curve_apply {z : E × ℝ} (h : Scaled f Φ z) (s : Time) :
    curve Φ z s = rescale Φ z s := by
  have hc : Continuous (fun r : Time => rescale Φ z r) :=
    continuous_iff_continuousAt.mpr fun r => (h.diff r r.property).continuousAt.comp
      continuous_subtype_val.continuousAt
  exact pack_apply hc s

end BoundaryArea.LC.IVP
