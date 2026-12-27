import BoundaryArea.GeoRecord

/-! 在接点附近更换坐标图时保持初值的联合正则性。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


theorem Stage.obtain_data (h : Stage I S z t p) (ha : Arc I S z γ t) :
    ∃ P : E → E × E, ContDiffAt ℝ 1 P z ∧ γ t ∈ (extChartAt I p).source ∧
      recordAt I p γ t = P z ∧ ∀ᶠ w in 𝓝 z,
        ∃ η, Arc I S w η t ∧ η t ∈ (extChartAt I p).source ∧ recordAt I p η t = P w := by
  obtain ⟨P,hP,hg⟩ := h
  obtain ⟨η,k,hq,he⟩ := hg.self_of_nhds
  exact ⟨P,hP,by rw [ha.unique k]; exact hq,(ha.same_record k p).trans he,hg⟩

theorem Stage.switch (h : Stage I S z t p) (ha : Arc I S z γ t)
    (hq : γ t ∈ (extChartAt I q).source) : Stage I S z t q := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨P,hP,hp,he,hg⟩ := h.obtain_data ha
  let φ := extChartAt I p
  let T := extChartAt I q ∘ φ.symm
  have hi := (ha.smooth _ ⟨ha.pos,le_rfl⟩).2.1
  have ht : ContDiffAt ℝ 3 T (P z).1 := by
    rw [← he]
    exact (change_smooth hp hq).contDiffAt (mem_interior_iff_mem_nhds.mp (interior_chart hp hi))
  have hn : ∀ᶠ y in 𝓝 (P z).1, y ∈ φ.target → φ.symm y ∈ (extChartAt I q).source := by
    rw [← he]
    have hu : ContinuousWithinAt φ.symm φ.target (φ (γ t)) :=
      continuousOn_extChartAt_symm p _ (φ.map_source hp)
    apply eventually_nhdsWithin_iff.mp
    apply hu.preimage_mem_nhdsWithin
    rw [φ.left_inv hp]
    exact extChartAt_source_mem_nhds' hq
  refine ⟨fun w => (T (P w).1,fderiv ℝ T (P w).1 (P w).2),?_,?_⟩
  · exact ((ht.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)).comp z hP.fst).prodMk
      (((ht.fderiv_right (show (1:WithTop ℕ∞)+1 ≤ 3 by norm_num)).comp z hP.fst).clm_apply hP.snd)
  filter_upwards [hg,hP.fst.continuousAt.eventually hn] with w hw hw'
  obtain ⟨η,hη,hu,hv⟩ := hw
  have hk : η t ∈ (extChartAt I q).source := by
    rw [← hv] at hw'
    have hh : φ.symm (φ (η t)) ∈ (extChartAt I q).source := hw' (φ.map_source hu)
    rwa [φ.left_inv hu] at hh
  refine ⟨η,hη,hk,?_⟩
  rw [← hv]
  exact (hη.smooth _ ⟨hη.pos,le_rfl⟩).change hu hk

end BoundaryArea.LC
