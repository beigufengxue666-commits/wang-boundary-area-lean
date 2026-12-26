import BoundaryArea.DiskMin
import BoundaryArea.MetricInterior
import BoundaryArea.BundleOrder

/-! 内点的正规坐标。使用同一张局部图，在中心附近逐点给出真实距离。 -/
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


def openChart (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (p : M) : OpenPartialHomeomorph M E where
  toFun := extChartAt I p
  invFun := (extChartAt I p).symm
  source := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' interior (extChartAt I p).target
  target := interior (extChartAt I p).target
  map_source' := fun _ h => h.2
  map_target' := by
    intro y hy
    have ht := interior_subset hy
    exact ⟨(extChartAt I p).map_target ht,show extChartAt I p ((extChartAt I p).symm y) ∈ _ from
      ((extChartAt I p).right_inv ht).symm ▸ hy⟩
  left_inv' := fun _ h => (extChartAt I p).left_inv h.1
  right_inv' := fun _ h => (extChartAt I p).right_inv (interior_subset h)
  open_source := (continuousOn_extChartAt p).isOpen_inter_preimage
    (by rw [extChartAt_source]; exact (chartAt H p).open_source) isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm p).mono interior_subset

omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem openChart_mem (hp : p ∈ I.interior M) : p ∈ (openChart I p).source := by
  have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
  refine ⟨mem_extChartAt_source p,mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← nhdsWithin_eq_nhds.mpr hn]
  exact extChartAt_target_mem_nhdsWithin p

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem center_disk (hp : p ∈ I.interior M) :
    ∃ d : NormalDisk (metricIn I p) (extChartAt I p p),
      ∀ᶠ q in 𝓝 p, let v := d.e.symm (extChartAt I p q);
        dist p q = Real.sqrt (metricIn I p (extChartAt I p p) v v) := by
  have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
  have hg := (metricIn_order (k:=3) I p).contDiffAt hn
  haveI : IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  obtain ⟨d⟩ := normal_disk (interiorMetric I hp) hg
  have hl := d.inv_limit.comp (continuousAt_extChartAt (I:=I) p).tendsto
  have hm : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (openChart_mem hp).2
  have hr : ∀ᶠ v in 𝓝 (0:E), GoodRay (metricIn I p) d.e v := d.germ.rays d.metric d.smooth
  refine ⟨d,?_⟩
  filter_upwards [d.distance_eq (fun _ _ => rfl),hl.eventually hr,
    hl.eventually (d.in_neighborhood (eventually_mem_set.mpr hm))] with q he hv ht
  exact (he _ rfl hv (fun t h => ht t h)).1

end BoundaryArea.LC
