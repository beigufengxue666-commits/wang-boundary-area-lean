import BoundaryArea.ChartPush
import BoundaryArea.Action

/-! 曲线在任意固定图中的速度平方，以及基于坐标的长度上界。 -/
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


theorem chart_norm {q : M} (h : q ∈ (extChartAt I p).source) (v : TangentSpace I q) :
    let y := extChartAt I p q
    let w : E := mfderiv I 𝓘(ℝ,E) (extChartAt I p) q v
    metricIn I p y w w = ‖v‖^2 := by
  have hm : q ∈ (trivAt I p).baseSet := by
    change q ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have hh := (trivAt I p).symmL_continuousLinearMapAt (R:=ℝ) hm v
  dsimp only
  have he : liftAt I p q (mfderiv I 𝓘(ℝ,E) (extChartAt I p) q v) = v :=
    (congrArg (liftAt I p q) (chart_push h v)).trans hh
  rw [metricIn,(extChartAt I p).left_inv h,metricAtPoint_apply,he,real_inner_self_eq_norm_sq]

theorem chart_velocity {c : ℝ → M} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ) I c t)
    (hp : c t ∈ (extChartAt I p).source) :
    let z := extChartAt I p ∘ c
    metricIn I p (z t) (deriv z t) (deriv z t) = ‖mfderiv 𝓘(ℝ) I c t 1‖^2 := by
  have he := mfderiv_comp t (mdifferentiableAt_extChartAt (I:=I) (x:=p)
    (show c t ∈ (chartAt H p).source by rwa [← extChartAt_source I])) hc
  rw [mfderiv_eq_fderiv] at he
  have hh : deriv (extChartAt I p ∘ c) t =
      (show E from mfderiv I 𝓘(ℝ,E) (extChartAt I p) (c t) (mfderiv 𝓘(ℝ) I c t 1)) := by
    rw [← fderiv_deriv,he]
    rfl
  dsimp only
  rw [hh]
  exact chart_norm hp _

variable [IsRiemannianManifold I M]

theorem travel_bound {z : ℝ → E} {D : ℝ} (hD : 0 ≤ D)
    (hc : ContDiffOn ℝ 1 z (Icc 0 1)) (ht : MapsTo z (Icc 0 1) (extChartAt I p).target)
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, metricIn I p (z t) (deriv z t) (deriv z t) ≤ D^2) :
    dist ((extChartAt I p).symm (z 0)) ((extChartAt I p).symm (z 1)) ≤ D := by
  let φ := extChartAt I p
  let c := φ.symm ∘ z
  have hd : ContMDiffOn 𝓘(ℝ) I 1 c (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.mpr hc) ht
  have hb (t) (h : t ∈ Ioo (0:ℝ) 1) : ‖mfderiv 𝓘(ℝ) I c t 1‖ ≤ D := by
    have hn := Icc_mem_nhds h.1 h.2
    have hf := (hd.contMDiffAt hn).mdifferentiableAt le_rfl
    have hp : c t ∈ φ.source := φ.map_target (ht (Ioo_subset_Icc_self h))
    have he : extChartAt I p ∘ c =ᶠ[𝓝 t] z := by
      filter_upwards [hn] with s hs
      exact φ.right_inv (ht hs)
    have hh := chart_velocity hf hp
    dsimp only at hh
    rw [he.eq_of_nhds,he.deriv_eq] at hh
    exact le_of_sq_le_sq (hh ▸ hv t h) hD
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  rw [← edist_dist,IsRiemannianManifold.out (I:=I)]
  refine le_trans (riemannianEDist_le_pathELength hd rfl rfl zero_le_one) ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, ENNReal.ofReal D := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t h
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hb t h)
    _ = _ := by simp [Real.volume_Ioo]

end BoundaryArea.LC
