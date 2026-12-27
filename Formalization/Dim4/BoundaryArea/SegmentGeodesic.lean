import BoundaryArea.InteriorRadial
import BoundaryArea.ActualVelocity

/-! 最短路在开区间上具有单位速度，并在每一张图中满足测地线方程。 -/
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

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem segment_geodesic (h : UnitSegment γ L) (ht : t ∈ Ioo 0 L)
    (hi : MapsTo γ (Ioo 0 L) (I.interior M)) :
    InCharts I γ (fun s => mfderiv 𝓘(ℝ) I γ s 1) t ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ ‖mfderiv 𝓘(ℝ) I γ t 1‖^2 = 1 ∧
      ContDiffAt ℝ 2 (extChartAt I (γ t) ∘ γ) t := by
  let p := γ t
  let x := extChartAt I p p
  let G := metricIn I p
  obtain ⟨d,w,hw,ha⟩ := interior_radial h ht (hi ht)
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp (hi ht))
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) d.metric.pos (by norm_num; exact hg) w
  norm_num only [Nat.cast_ofNat] at hΦ
  let f := fun s : ℝ => ((x,w),s-t)
  have hf : ContDiff ℝ 2 f := contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  have hf₀ : f t = ((x,w),0) := by simp [f]
  have hl : Tendsto f (𝓝 t) (𝓝 ((x,w),0)) := by
    rw [← hf₀]; exact hf.continuous.tendsto _
  have he : Tendsto (fun s => (w,s-t)) (𝓝 t) (𝓝 (w,0)) := by
    simpa using (continuous_const (y:=w) |>.prodMk (continuous_id.sub (continuous_const (y:=t)))).tendsto t
  have hh := hΦ.mono fun _ hs => And.intro (hs.1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)) hs.2
  let c := fun s => (Φ (f s)).1
  let v := fun s => (Φ (f s)).2
  have hk : (extChartAt I p ∘ γ) =ᶠ[𝓝 t] c := by
    filter_upwards [ha,he.eventually (d.germ.agrees hh)] with s hs hg'
    exact hs.trans hg'
  have hreg : ContDiffAt ℝ 2 c t := by
    have hc : ContDiffAt ℝ 2 Φ (f t) := by rw [hf₀]; exact hΦ.self_of_nhds.1
    exact (hc.comp t hf.contDiffAt).fst
  have heq : ∀ᶠ s in 𝓝 t, GeodesicAt G c v s := by
    filter_upwards [hl.eventually hΦ] with s hs
    have hb : HasDerivAt (fun u => u-t) (1:ℝ) s := (hasDerivAt_id' s).sub_const t
    exact ⟨by simpa only [one_smul] using hs.2.2.1.scomp s hb,
      by simpa only [one_smul] using hs.2.2.2.scomp s hb⟩
  have h₀ : Φ (f t) = (x,w) := by rw [hf₀]; exact hΦ.self_of_nhds.2.1
  have hspeed : G (c t) (v t) (v t) = 1 := by simp only [c,v,h₀]; exact hw
  haveI : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  have hc := h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hgeo : ∀ᶠ s in 𝓝 t, ContinuousAt γ s ∧ γ s ∈ (extChartAt I p).source ∧
      γ s ∈ I.interior M ∧ extChartAt I p (γ s) = c s ∧ GeodesicAt (metricIn I p) c v s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I) p),
      hk,heq] with s hs hsrc he' hg'
    exact ⟨h.cont.continuousAt (Icc_mem_nhds hs.1 hs.2),hsrc,hi hs,he',hg'⟩
  obtain ⟨hc',hm,hn⟩ := actual_velocity hgeo hspeed
  exact ⟨hc',hm,hn,hreg.congr_of_eventuallyEq hk⟩

end BoundaryArea.LC
