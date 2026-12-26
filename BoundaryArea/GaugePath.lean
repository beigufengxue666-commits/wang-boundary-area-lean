import BoundaryArea.ChartTravel

/-! 在同一个邻域里，一切微分范数不超过一的实值函数同时给出距离下界。 -/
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

def Gauge (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (p : M) (D : Set M) (F : E → ℝ) : Prop :=
  ∀ q ∈ D, ContDiffAt ℝ 1 F (extChartAt I p q) ∧ ∀ u : E,
    (fderiv ℝ F (extChartAt I p q) u)^2 ≤ metricIn I p (extChartAt I p q) u u

theorem gauge_path {D : Set M} {F : E → ℝ} (h : Gauge I p D F) {γ : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) (hd : MapsTo γ (Icc 0 1) D)
    (hp : D ⊆ (extChartAt I p).source) :
    ‖F (extChartAt I p (γ 1)) - F (extChartAt I p (γ 0))‖ₑ ≤ pathELength I γ 0 1 := by
  let z := extChartAt I p ∘ γ
  have hz : ContDiffOn ℝ 1 z (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    apply ContMDiffOn.comp (I':=I) (t:=(chartAt H p).source) contMDiffOn_extChartAt hc
    rw [← extChartAt_source I]
    exact fun _ ht => hp (hd ht)
  have hF : ContDiffOn ℝ 1 (F ∘ z) (Icc 0 1) := by
    intro s hs
    exact (h _ (hd hs)).1.comp_contDiffWithinAt s (hz s hs)
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF zero_le_one).trans
  rw [← restrict_Ioo_eq_restrict_Icc,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hh := Icc_mem_nhds ht.1 ht.2
  have hm := (hc.contMDiffAt hh).mdifferentiableAt le_rfl
  have ht' := hd (Ioo_subset_Icc_self ht)
  have he := chart_velocity hm (hp ht')
  have hv := (h _ ht').2 (deriv z t)
  have ha : HasDerivAt (F ∘ z) (fderiv ℝ F (z t) (deriv z t)) t :=
    ((h _ ht').1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t
      ((hz.contDiffAt hh).differentiableAt le_rfl).hasDerivAt
  rw [ha.deriv,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  exact hv.trans_eq he

theorem gauges_near [IsRiemannianManifold I M] {D : Set M} (hD : D ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, ∀ F, Gauge I p D F →
      F (extChartAt I p q) - F (extChartAt I p p) ≤ dist p q := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hD (extChartAt_source_mem_nhds (I:=I) p))
  filter_upwards [ball_mem_nhds p hr] with q hq
  intro F hf
  have hq' : dist p q < r := by rw [dist_comm]; exact hq
  by_contra! hbad
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hq' hbad)
  have h₀ := dist_nonneg.trans_lt hR
  have he : riemannianEDist I p q < ENNReal.ofReal R := by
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

end BoundaryArea.LC
