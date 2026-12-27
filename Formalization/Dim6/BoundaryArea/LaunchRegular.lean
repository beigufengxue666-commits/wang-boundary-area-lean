import BoundaryArea.LaunchEquation

/-! 初始邻域内平行标架、曲率矩阵及变分矩阵的正则性。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {m : ℕ} {x v : E} {e : Fin m → E} {F : Fin m → ℝ → E} {Φ : (E × E) × ℝ → E × E}


theorem one_from_derivative {f v : ℝ → E}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (v t) t ∧ ContinuousAt v t) :
    ContDiffAt ℝ 1 f 0 := by
  let L := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (v t)
  refine contDiffAt_one_iff.mpr ⟨L,_,h,?_,fun _ ht => ht.1⟩
  intro t ht
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.continuousAt.comp ht.2).continuousWithinAt

namespace Launched
variable (d : Launched g Φ x v e F)
include d

theorem track_smooth : ContDiffAt ℝ 3 (track Φ x v) 0 ∧ ContDiffAt ℝ 3 (rate Φ x v) 0 := by
  have h : ContDiffAt ℝ 3 (fun s : ℝ => Φ ((x,v),s)) 0 :=
    d.regular.self_of_nhds.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨h.fst,h.snd⟩

variable [FiniteDimensional ℝ E]

theorem frame_smooth (i : Fin m) : ContDiffAt ℝ 1 (F i) 0 := by
  let c := track Φ x v
  let u := rate Φ x v
  let W := fun t => -gamma g (c t) (u t) (F i t)
  have hg : MetricAt g (c 0) := by unfold c; rw [d.origin]; exact d.metric
  apply one_from_derivative (v:=W)
  filter_upwards [d.parallel i,track_geo d.regular,
    d.track_smooth.1.continuousAt.eventually hg.eventually] with t ht hh hm
  have hk := ht.2
  rw [covD_value hh.1 ht.1.hasDerivAt] at hk
  have hw : deriv (F i) t = W t := eq_neg_of_add_eq_zero_left hk
  exact ⟨hw ▸ ht.1.hasDerivAt,(((hm.regular.continuousAt.comp hh.1.continuousAt).clm_apply
    hh.2.continuousAt).clm_apply ht.1.continuousAt).neg⟩

theorem j_smooth (i j : Fin m) :
    ContDiffAt ℝ 1 (fun t => variationJ g Φ x v e F t i j) 0 := by
  have hg : ContDiffAt ℝ 1 g (track Φ x v 0) := by
    rw [d.origin]; exact d.metric.smooth.of_le (by norm_num)
  have ht : ContDiffAt ℝ 1 (fun s : ℝ => ((0:ℝ),s)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hy := ((partialD_two varDir (d.angular j).smooth).of_le
    (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp 0 ht
  exact ((hg.comp 0 (d.track_smooth.1.of_le (by norm_num))).clm_apply hy).clm_apply (d.frame_smooth i)

theorem k_smooth (hg : ContDiffAt ℝ 3 g x) (i j : Fin m) :
    ContDiffAt ℝ 1 (fun t => variationK g Φ x v F t i j) 0 := by
  have hc := d.track_smooth.1.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
  have hv := d.track_smooth.2.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
  have hγ : ContDiffAt ℝ 2 (gamma g) (track Φ x v 0) := by
    rw [d.origin]; exact gamma_order d.metric.pos (by norm_num; exact hg)
  have h₁ := (hγ.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp 0 hc
  have h₂ := (hγ.fderiv_right (m:=1) (by norm_num)).comp 0 hc
  have h₃ : ContDiffAt ℝ 1 g (track Φ x v 0) := by
    rw [d.origin]; exact d.metric.smooth.of_le (by norm_num)
  have he := d.frame_smooth j
  have hR := (((h₂.clm_apply he).clm_apply hv).clm_apply hv).add
    ((h₁.clm_apply he).clm_apply ((h₁.clm_apply hv).clm_apply hv))
  have hS := (((h₂.clm_apply hv).clm_apply he).clm_apply hv).add
    ((h₁.clm_apply hv).clm_apply ((h₁.clm_apply he).clm_apply hv))
  exact ((h₃.comp 0 hc).clm_apply (hR.sub hS)).clm_apply (d.frame_smooth i)

theorem w_smooth (hg : ContDiffAt ℝ 3 g x) (i j : Fin m) :
    ContDiffAt ℝ 1
      (fun t => (-(variationK g Φ x v F t * variationJ g Φ x v e F t)) i j) 0 := by
  simp only [neg_apply,Matrix.mul_apply]
  apply ContDiffAt.neg
  exact ContDiffAt.sum fun k _ => (d.k_smooth hg i k).mul (d.j_smooth k j)

end Launched
end BoundaryArea.LC
