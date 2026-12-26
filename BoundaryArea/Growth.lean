import BoundaryArea.StrictVolume
import BoundaryArea.Parametrization

/-! # 三维边界极点球的体积上界
只用单点处的正交坐标。对任意缩小尺度都可改从充分大的指标开始。 -/
noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped NNReal ENNReal
namespace BoundaryArea.Weak
open Intrinsic MetricVolume
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {p : S}

theorem growth {P : S → Space 3} (h : OrthogonalChart P p) :
    ∃ B : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ), (μH[((3:ℕ):ℝ)] : Measure S).real (ball p (2*δ)) ≤ B * δ^3 := by
  let ν : Measure (Space 3) := μH[((3:ℕ):ℝ)]
  haveI : ν.IsAddHaarMeasure := by
    simpa [ν,Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space 3):ℝ)] : Measure (Space 3)).IsAddHaarMeasure)
  obtain ⟨U,hU,hc⟩ := h.2 2 (by norm_num)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨512 * ν.real (ball 0 1),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<r/2 by positivity))] with δ hδ hd
  change 0 < δ at hδ
  change δ < r/2 at hd
  have hs : ball p (2*δ) ⊆ U := (ball_subset_ball (by linarith : 2*δ ≤ r)).trans hrU
  have hp : p ∈ U := mem_of_mem_nhds hU
  have hi : P '' ball p (2*δ) ⊆ ball (P p) (4*δ) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ha,_⟩ := hc x (hs hx) p hp
    norm_num at ha
    exact mem_ball.mpr (by linarith only [ha,mem_ball.mp hx])
  have hh := MetricVolume.compare (m:=3) (f:=P) (g:=id)
    (s:=ball p (2*δ)) (fun x hx y hy => (hc x (hs hx) y (hs hy)).2)
  rw [image_id] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left (measure_mono hi) (zero_le _))
  change μH[((3:ℕ):ℝ)] (ball p (2*δ)) ≤ (↑(2:ℝ≥0):ℝ≥0∞)^3 * ν (ball (P p) (4*δ)) at he
  have hv := ENNReal.toReal_mono (by finiteness) he
  rw [Measure.addHaar_ball_of_pos ν _ (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hv
  unfold Measure.real
  apply hv.trans
  norm_num [Space]
  exact le_of_eq (by ring)

end BoundaryArea.Weak
