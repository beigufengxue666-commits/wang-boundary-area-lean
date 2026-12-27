import BoundaryArea.ShortChord
import BoundaryArea.NormalDisk

/-! 两段径向线若首尾相接仍为距离线，则在接点的射出速度恰好相反。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))


theorem opposite (he : EqOn g (metricIn I p) (range I)) {v w : E}
    (hv : g (extChartAt I p p) v v = 1) (hw : g (extChartAt I p p) w w = 1)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I ∧
      dist ((extChartAt I p).symm (radial d.e v t)) ((extChartAt I p).symm (radial d.e w t))
        = 2*t) : w = -v := by
  let x := extChartAt I p p
  by_contra hn
  have hp : 0 < g x (w+v) (w+v) := d.metric.pos.pos _ (by
    intro h; exact hn (eq_neg_of_add_eq_zero_left h))
  have hgap : g x (w-v) (w-v) < (2:ℝ)^2 := by
    unfold x at hp ⊢
    simp only [map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      hv,hw] at hp ⊢
    linarith
  have hd := d.metric.pos.nonneg (w-v)
  obtain ⟨R,hR,hR'⟩ := exists_between ((Real.sqrt_lt hd (by norm_num : (0:ℝ) ≤ 2)).mpr hgap)
  have h₀ := (Real.sqrt_nonneg _).trans_lt hR
  have hder (b : E) : HasDerivAt (radial d.e b) b 0 := by
    have hu : HasFDerivAt d.e (ContinuousLinearMap.id ℝ E) ((0:ℝ) • b) := by
      rw [zero_smul]
      exact d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
    have hb : HasDerivAt (fun s : ℝ => s • b) b 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const b
    exact hu.comp_hasDerivAt 0 hb
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), radial d.e v t ∈ range I ∧ radial d.e w t ∈ range I :=
    hs.mono fun _ h => ⟨h.1,h.2.1⟩
  have hc := chord_bound he d.metric.smooth.continuousAt (hder v) (hder w)
    (by rw [radial,zero_smul,d.germ.origin]) (by rw [radial,zero_smul,d.germ.origin]) h₁ h₀ ((Real.sqrt_lt hd h₀.le).mp hR)
  obtain ⟨t,ht,ha,hb⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hs.and hc)).exists
  rw [ha.2.2,mul_comm] at hb
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_left hR' ht)

end NormalDisk
end BoundaryArea.LC
