import BoundaryArea.Shortest
import BoundaryArea.UnitSegment

/-! 全局最短射线的图。对每一固定时刻施加闭条件，曲线空间取逐点收敛拓扑。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Metric Topology
namespace BoundaryArea.Intrinsic.Flow
variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M} (f : Flow E p) {r : ℝ} {z : E} {γ η : ℝ → M}

structure Continues (r : ℝ) (z : E) (γ : ℝ → M) : Prop where
  start : γ 0 = p
  isom : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (γ s) (γ t) = |s-t| * ‖z‖
  germ : ∀ s ∈ Icc (0:ℝ) 1, s * ‖z‖ < r → s • z ∈ f.T ∧ γ s = f.F (s • z)

def trajectories (r : ℝ) : Set (E × (ℝ → M)) := {b | f.Continues r b.1 b.2}

theorem closed_trajectories (r : ℝ) : IsClosed (f.trajectories r) := by
  let X := E × (ℝ → M)
  have hc (t : ℝ) : Continuous (fun b : X => b.2 t) :=
    (continuous_apply t).comp continuous_snd
  have hn : Continuous (fun b : X => ‖b.1‖) := continuous_fst.norm
  let P := {b : X | b.2 0 = p}
  let Q := fun s t : ℝ => {b : X | dist (b.2 s) (b.2 t) = |s-t| * ‖b.1‖}
  let A := fun s : ℝ => {b : X | r ≤ s * ‖b.1‖}
  let B := fun s : ℝ => {b : X | s • b.1 ∈ f.T ∧ b.2 s = f.F (s • b.1)}
  have hb (s : ℝ) : IsClosed (B s) := by
    let T := (fun b : X => s • b.1) ⁻¹' f.T
    have hs : Continuous (fun b : X => s • b.1) := continuous_const.smul continuous_fst
    have ht : ContinuousOn (fun b : X => f.F (s • b.1)) T :=
      f.cont.comp hs.continuousOn (mapsTo_preimage _ _)
    have he : B s = T ∩ (fun b : X => dist (b.2 s) (f.F (s • b.1))) ⁻¹' {(0:ℝ)} := by
      ext b
      simp only [B,T,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_singleton_iff,dist_eq_zero]
    rw [he]
    exact (continuous_dist.comp_continuousOn ((hc s).continuousOn.prodMk ht)).preimage_isClosed_of_isClosed
      (f.closed.preimage hs) isClosed_singleton
  have he : f.trajectories r = P ∩
      (⋂ s ∈ Icc (0:ℝ) 1, ⋂ t ∈ Icc (0:ℝ) 1, Q s t) ∩
      (⋂ s ∈ Icc (0:ℝ) 1, A s ∪ B s) := by
    ext b
    simp only [trajectories,mem_setOf_eq,P,Q,A,B,mem_inter_iff,mem_iInter,mem_union]
    exact ⟨fun h => ⟨⟨h.start,h.isom⟩,fun s hs =>
      or_iff_not_imp_left.mpr (fun hn' => h.germ s hs (lt_of_not_ge hn'))⟩,
      fun h => ⟨h.1.1,h.1.2,fun s hs hh => (h.2 s hs).resolve_left hh.not_ge⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (hc 0) continuous_const) ?_) ?_
  · exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_eq ((hc s).dist (hc t)) (continuous_const.mul hn)
  · exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (continuous_const.mul hn)).union (hb s)

variable {f}
theorem Continues.truncate (h : f.Continues r z γ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f.Continues r (t • z) (fun s => γ (s*t)) := by
  have hm (s) (hs : s ∈ Icc (0:ℝ) 1) : s*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
  refine ⟨by simpa only [zero_mul] using h.start,?_,?_⟩
  · intro a ha b hb
    rw [h.isom _ (hm a ha) _ (hm b hb),← sub_mul,abs_mul,norm_smul,Real.norm_eq_abs,mul_assoc]
  · intro a ha he
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,← mul_assoc] at he
    rw [smul_smul]
    exact h.germ _ (hm a ha) he

end BoundaryArea.Intrinsic.Flow
