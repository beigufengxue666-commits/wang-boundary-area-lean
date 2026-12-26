import BoundaryArea.MetricTangent
import BoundaryArea.LogGradient
import BoundaryArea.LogLinear

/-! 单位速的度量最短线在正规图中是线段。无须预设可微性或内点性。 -/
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


theorem log_segment (he : EqOn g (metricIn I p) (range I))
    (hd : ContDiffAt ℝ 3 g (extChartAt I p p))
    (hdist : ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q);
      dist p q = Real.sqrt (g (extChartAt I p p) v v)) :
    ∃ r : ℝ, 0 < r ∧ ∀ l ∈ Ioc 0 r, ∀ γ : ℝ → M, γ 0 = p →
      (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (γ s) (γ t) = |s-t|) →
      ∃ w, g (extChartAt I p p) w w = 1 ∧ ∀ t ∈ Icc 0 l,
        γ t ∈ (extChartAt I p).source ∧ extChartAt I p (γ t) = d.e (t • w) ∧
          d.e.symm (extChartAt I p (γ t)) = t • w := by
  let φ := extChartAt I p
  let x := φ p
  have ht := (continuousAt_extChartAt (I:=I) p).tendsto
  have ha := ht.eventually (d.unit_gradient.and (d.metric.eventually.and
    ((hd.eventually (by simp)).and ((d.inverse.eventually (by simp)).and d.inverse_eq))))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp (ha.and
    (hdist.and (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I) p))))
  refine ⟨r/2,half_pos hr,?_⟩
  intro l hl γ h₀ hγ
  let z := φ ∘ γ
  let v := d.e.symm ∘ z
  have ho (s) (hs : s ∈ Icc 0 l) : dist p (γ s) = s := by
    have h := hγ 0 ⟨le_rfl,hl.1.le⟩ s hs
    rwa [h₀,zero_sub,abs_neg,abs_of_nonneg hs.1] at h
  have hb (s) (hs : s ∈ Icc 0 l) : γ s ∈ ball p r := by
    rw [mem_ball,dist_comm,ho s hs]
    exact (hs.2.trans hl.2).trans_lt (half_lt_self hr)
  have hc : ContinuousOn γ (Icc 0 l) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun t ht he' => ?_⟩
    rwa [hγ t ht s hs,← Real.dist_eq]
  have hv : ContinuousOn v (Icc 0 l) := fun s hs =>
    ((hh _ (hb s hs)).1.2.2.2.1.continuousAt.comp
      (continuousAt_extChartAt' (hh _ (hb s hs)).2.2)).comp_continuousWithinAt (hc s hs)
  have hu (s) (hs : s ∈ Icc 0 l) : Real.sqrt (g x (v s) (v s)) = s :=
    ((hh _ (hb s hs)).2.1).symm.trans (ho s hs)
  have hvel (t) (ht' : t ∈ Ioo 0 l) : HasDerivAt v (t⁻¹ • v t) t := by
    have hi := Ioo_subset_Icc_self ht'
    obtain ⟨⟨hgrad,hm,hreg,_⟩,_,hsrc⟩ := hh _ (hb t hi)
    have heq : g x (v t) (v t) = t^2 := by
      have hw : 0 ≤ g x (v t) (v t) := d.metric.pos.nonneg _
      simpa only [hu t hi] using (Real.sq_sqrt hw).symm
    obtain ⟨V,hV,hF,hD,hA⟩ := hgrad t ht'.1 heq
    have ht₀ := Icc_mem_nhds ht'.1 ht'.2
    have hdγ : HasDerivAt z V t := by
      apply metric_tangent (γ:=γ) he hsrc hm hreg hV hF (hc.continuousAt ht₀)
      filter_upwards [ht₀] with s hs
      refine ⟨?_,(hγ t hi s hs).trans_le (abs_sub_comm t s).le⟩
      unfold softNorm
      rw [add_zero]
      exact hu s hs
    exact (hD.comp_hasDerivAt t hdγ).congr_deriv hA
  refine ⟨l⁻¹ • v l,?_,?_⟩
  · have hw : 0 ≤ g x (v l) (v l) := d.metric.pos.nonneg _
    have hsq := Real.sq_sqrt hw
    rw [hu l ⟨hl.1.le,le_rfl⟩] at hsq
    rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← hsq]
    have hn := hl.1
    field_simp
  · intro t ht'
    have heq : v t = t • l⁻¹ • v l := by
      rw [smul_smul,← div_eq_mul_inv]
      exact log_linear hl.1 hv hvel t ht'
    have hi : d.e (v t) = φ (γ t) := (hh _ (hb t ht')).1.2.2.2.2
    exact ⟨(hh _ (hb t ht')).2.2,hi.symm.trans (congrArg d.e heq),heq⟩

end NormalDisk
end BoundaryArea.LC
