import BoundaryArea.InteriorDisk
import BoundaryArea.NormalCoordinates

/-! 将度量意义的等距微分转换成刚性论证所要求的、保中心距离的局部图。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]


theorem centered_differential {F : E → M} {z : E} {D : E →L[ℝ] E}
    (hp : F z ∈ I.interior M)
    (hd : HasStrictFDerivAt (extChartAt I (F z) ∘ F) D z)
    (hi : ∀ v, metricIn I (F z) (extChartAt I (F z) (F z)) (D v) (D v) = inner ℝ v v) :
    ChartDifferential F z := by
  let p := F z
  let x := extChartAt I p p
  obtain ⟨d,hdist⟩ := center_disk hp
  have hin : Function.Injective D.toLinearMap := by
    intro a b h
    have h₀ : D (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hh := hi (a-b)
    rw [h₀,map_zero,real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm))
  have hsu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hin
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hin,hsu⟩).toContinuousLinearEquiv
  let φ := ((openChart I p).trans d.e.symm).trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ d.e.target := by
    have hy := d.e.map_source d.source
    rw [d.germ.origin] at hy
    exact hy
  refine ⟨φ,LinearIsometryEquiv.refl ℝ E,⟨⟨openChart_mem hp,hx⟩,mem_univ _⟩,?_,?_⟩
  · filter_upwards [hdist] with q hq
    let u := d.e.symm (extChartAt I p q)
    have hv := hi (L.symm u)
    change metricIn I p x (L (L.symm u)) (L (L.symm u)) = _ at hv
    rw [L.apply_symm_apply,real_inner_self_eq_norm_sq] at hv
    have hz : φ p = 0 := by
      change L.symm (d.e.symm (extChartAt I p p)) = 0
      rw [d.center,map_zero]
    change dist (φ q) (φ p) = dist q p
    rw [hz,dist_zero_right,dist_comm q p]
    change dist p q = Real.sqrt (metricIn I p x u u) at hq
    rw [hq,hv,Real.sqrt_sq (norm_nonneg _)]
    rfl
  · have hh : fderiv ℝ d.e.symm x = ContinuousLinearMap.id ℝ E := by
      ext v
      have ht := d.inverse_deriv.self_of_nhds v
      rw [d.center,(d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))).fderiv] at ht
      exact ht
    have hg : HasStrictFDerivAt d.e.symm (ContinuousLinearMap.id ℝ E) x := by
      rw [← hh]
      exact d.inverse.hasStrictFDerivAt (by norm_num)
    have ha : HasStrictFDerivAt (d.e.symm ∘ (extChartAt I p ∘ F)) (L : E →L[ℝ] E) z :=
      hg.comp z hd
    have he := L.symm.toContinuousLinearMap.hasStrictFDerivAt.comp z ha
    have h₁ : L.symm.toContinuousLinearMap.comp (L : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext b; exact L.symm_apply_apply b
    rw [h₁] at he
    exact he

end BoundaryArea.LC
