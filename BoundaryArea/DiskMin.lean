import BoundaryArea.DiskCost
import BoundaryArea.DiskStay

/-! 从单个边界点到各近点的短测地线。距离公式由上下界相合得到。 -/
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

theorem distance_eq (he : EqOn g (metricIn I p) (range I)) :
    ∀ᶠ q in 𝓝 p, ∀ v, d.e.symm (extChartAt I p q) = v →
      GoodRay g d.e v → MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target →
      dist p q = Real.sqrt (g (extChartAt I p p) v v) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist ((extChartAt I p).symm (radial d.e v t)) q ≤ (1-t) * dist p q := by
  have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
  filter_upwards [d.distance_lower he,extChartAt_source_mem_nhds (I:=I) p,
    ht.eventually d.inverse_eq] with q hq hp hh
  intro v hv hg hm
  have h₀ : (extChartAt I p).symm (radial d.e v 0) = p := by
    rw [(d.begins v).1,(extChartAt I p).left_inv (mem_extChartAt_source p)]
  have h₁ : (extChartAt I p).symm (radial d.e v 1) = q := by
    rw [radial,one_smul,← hv,hh,(extChartAt I p).left_inv hp]
  dsimp only at hq
  rw [hv] at hq
  have hu := d.subcost he hg hm le_rfl zero_le_one le_rfl
  rw [h₀,h₁,sub_zero,one_mul] at hu
  have hd := hu.antisymm hq
  refine ⟨hd,?_⟩
  intro t ht'
  have hc := d.subcost he hg hm ht'.1 ht'.2 le_rfl
  rwa [h₁,← hd] at hc

theorem minimizing {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I p) (range I))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I p p) = 0)
    (hb : Bent g h (extChartAt I p p)) :
    ∀ᶠ q in 𝓝 p, q ≠ p →
      let v := d.e.symm (extChartAt I p q)
      GoodRay g d.e v ∧ 0 < h v ∧ MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target ∧
        dist p q = Real.sqrt (g (extChartAt I p p) v v) ∧
        ∀ t ∈ Icc (0:ℝ) 1, dist ((extChartAt I p).symm (radial d.e v t)) q ≤ (1-t)*dist p q := by
  have ht : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
  have hl := d.inv_limit.comp ht.tendsto
  have htar : ∀ᶠ y in 𝓝 (extChartAt I p p), y ∈ range I → y ∈ (extChartAt I p).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin p))
  have hg : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [d.distance_eq he,extChartAt_source_mem_nhds (I:=I) p,ht.eventually d.inverse_eq,
    hl.eventually (d.in_neighborhood htar),hl.eventually (d.stay hb hx),hl.eventually hg]
    with q hd hp hi hu hs hv
  intro hq
  let v := d.e.symm (extChartAt I p q)
  have hn : v ≠ 0 := by
    intro hz
    apply hq
    apply (extChartAt I p).injOn hp (mem_extChartAt_source p)
    exact hi.symm.trans ((congrArg d.e hz).trans d.germ.origin)
  have heq : d.e v = extChartAt I p q := hi
  have hp' : d.e v ∈ range I := by rw [heq]; exact mem_range_self _
  rw [hr] at hp'
  obtain ⟨ha,hw⟩ := hs hn hp'
  have hm : MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target := by
    intro t ht'
    apply hu t ht'
    rw [hr]
    exact ha t ht'
  exact ⟨hv,hw,hm,hd v rfl hv hm⟩

end NormalDisk
end BoundaryArea.LC
