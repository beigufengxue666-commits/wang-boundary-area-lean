import BoundaryArea.GaugePath
import BoundaryArea.NormalDisk

/-! 固定图的任意中心点处的距离下界，以便沿给定的最短路移动中心。 -/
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

theorem gauges_from [IsRiemannianManifold I M] {o : M}
    (ho : o ∈ (extChartAt I p).source) {D : Set M} (hD : D ∈ 𝓝 o) :
    ∀ᶠ q in 𝓝 o, ∀ F, Gauge I p D F →
      F (extChartAt I p q) - F (extChartAt I p o) ≤ dist o q := by
  have ht' : (extChartAt I p).source ∈ 𝓝 o := by
    rw [extChartAt_source] at ho ⊢
    exact (chartAt H p).open_source.mem_nhds ho
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hD ht')
  filter_upwards [ball_mem_nhds o hr] with q hq
  intro F hf
  have hq' : dist o q < r := by rw [dist_comm]; exact hq
  by_contra! hbad
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hq' hbad)
  have h₀ := dist_nonneg.trans_lt hR
  have he : riemannianEDist I o q < ENNReal.ofReal R := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff h₀).mpr hR
  obtain ⟨γ,ha,hb',hc,hL⟩ := exists_lt_of_riemannianEDist_lt he
  let V := D ∩ (extChartAt I p).source
  have ht : MapsTo γ (Icc 0 1) V := by
    intro t h
    apply hb
    rw [mem_ball,dist_comm]
    have hl := riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc_right h.2))
      ha (rfl : γ t = γ t) h.1
    rw [← IsRiemannianManifold.out,edist_dist] at hl
    have hh : pathELength I γ 0 t ≤ pathELength I γ 0 1 := by gcongr; exact h.2
    exact ((ENNReal.ofReal_lt_ofReal_iff h₀).mp ((hl.trans hh).trans_lt hL)).trans
      (hR'.trans_le (min_le_left _ _))
  have hm := (gauge_path (D:=V) (F:=F) (I:=I) (p:=p) (fun x hx => hf x hx.1) hc ht
    inter_subset_right).trans_lt hL
  rw [ha,hb',← ofReal_norm_eq_enorm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff h₀] at hm
  exact (lt_irrefl R) ((hR'.trans_le (min_le_right _ _)).trans ((le_abs_self _).trans_lt hm))

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable {o : M} (d : NormalDisk g (extChartAt I p o))

theorem moving_lower (ho : o ∈ (extChartAt I p).source) (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 o, let v := d.e.symm (extChartAt I p q); Real.sqrt (g (extChartAt I p o) v v) ≤ dist o q := by
  let x := extChartAt I p o
  let A := fun ε => softNorm (g x) d.e.symm ε
  let D := {q | ∀ ε : ℝ, 0 < ε → ContDiffAt ℝ 1 (A ε) (extChartAt I p q) ∧
    ∀ b, (fderiv ℝ (A ε) (extChartAt I p q) b)^2 ≤
      metricIn I p (extChartAt I p q) b b}
  have hD : D ∈ 𝓝 o := by
    have ht : ContinuousAt (extChartAt I p) o := continuousAt_extChartAt' ho
    filter_upwards [ht.eventually d.gradient] with q hq
    intro ε hε
    have hh := hq ε hε
    rw [he (show extChartAt I p q ∈ range I from mem_range_self _)] at hh
    exact hh
  filter_upwards [gauges_from ho hD] with q hq
  let v := d.e.symm (extChartAt I p q)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Real.sqrt (g x v v + ε) - Real.sqrt ε ≤ dist o q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : Gauge I p D (A ε) := fun _ h => h ε hε
    have hv := hq _ hu
    change Real.sqrt (g x v v + ε) - Real.sqrt (g x (d.e.symm x) (d.e.symm x) + ε) ≤ _ at hv
    have hz : d.e.symm x = 0 := d.center
    simpa only [hz,map_zero,ContinuousLinearMap.zero_apply,zero_add] using hv
  have ht : Continuous (fun ε => Real.sqrt (g x v v + ε) - Real.sqrt ε) :=
    (continuous_const.add continuous_id).sqrt.sub continuous_id.sqrt
  have hl := le_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) hh
  simpa only [add_zero,Real.sqrt_zero,sub_zero] using hl

end NormalDisk
end BoundaryArea.LC
