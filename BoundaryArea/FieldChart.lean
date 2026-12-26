import BoundaryArea.BoundaryChange

/-! 将流形向量场写入任意首选图，并证明图之间的转换。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {p q x : M} (X : ∀ y : M, TangentSpace I y)

def fieldIn (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (p : M)
    (X : ∀ y : M, TangentSpace I y) (z : E) : E :=
  let y := (extChartAt I p).symm z
  (trivAt I p).continuousLinearMapAt ℝ y (X y)

theorem field_center (hp : x ∈ (extChartAt I p).source) :
    fieldIn I p X (extChartAt I p x) = (trivAt I p).continuousLinearMapAt ℝ x (X x) := by
  exact congrArg (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y))
    ((extChartAt I p).left_inv hp)

theorem field_lift (hp : x ∈ (extChartAt I p).source) :
    liftAt I p x (fieldIn I p X (extChartAt I p x)) = X x := by
  rw [field_center X hp]
  apply Trivialization.symmL_continuousLinearMapAt
  change x ∈ (chartAt H p).source
  rwa [← extChartAt_source I]

theorem field_change (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    fieldIn I q X (extChartAt I q x) =
      tangentCoordChange I p q x (fieldIn I p X (extChartAt I p x)) := by
  have h : x ∈ (trivAt I q).baseSet := by
    change x ∈ (chartAt H q).source
    rwa [← extChartAt_source I]
  rw [field_center X hq]
  conv_lhs => rw [← field_lift X hp,← lift_change hp hq]
  exact (trivAt I q).continuousLinearMapAt_symmL (R:=ℝ) h _

def SmoothFieldAt (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (X : ∀ y : M, TangentSpace I y) (x : M) : Prop :=
  ContMDiffAt I (I.prod 𝓘(ℝ,E)) 1 (fun y => TotalSpace.mk' E y (X y)) x

theorem field_regular (hp : x ∈ (extChartAt I p).source) (hs : SmoothFieldAt I X x) :
    ContDiffWithinAt ℝ 1 (fieldIn I p X) (range I) (extChartAt I p x) := by
  have hx : x ∈ (trivAt I p).baseSet := by
    change x ∈ (chartAt H p).source
    rwa [← extChartAt_source I]
  have ht := ((trivAt I p).contMDiffAt_section_iff (IB:=I) (n:=1) hx).mp hs
  have hg : ContMDiffAt I 𝓘(ℝ,E) 1
      (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y)) x := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [(trivAt I p).open_baseSet.mem_nhds hx] with y hy
    have hy' : y ∈ (chartAt H p).source := hy
    unfold trivAt
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
    rfl
  have hc := contMDiffWithinAt_extChartAt_symm_range (n:=1) p ((extChartAt I p).map_source hp)
  have ha : ContMDiffAt I 𝓘(ℝ,E) 1 (fun y => (trivAt I p).continuousLinearMapAt ℝ y (X y))
      ((extChartAt I p).symm (extChartAt I p x)) := by rwa [(extChartAt I p).left_inv hp]
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (ha.comp_contMDiffWithinAt _ hc)

theorem field_germ (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    let T := extChartAt I q ∘ (extChartAt I p).symm
    fieldIn I q X ∘ T =ᶠ[𝓝[range I] (extChartAt I p x)]
      fun z => fderivWithin ℝ T (range I) z (fieldIn I p X z) := by
  have hc : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range' hp).le
  dsimp only
  filter_upwards [extChartAt_target_mem_nhdsWithin' hp,hc (extChartAt_source_mem_nhds' hq)]
    with z hz hu
  have he := field_change X ((extChartAt I p).map_target hz)
    (show (extChartAt I p).symm z ∈ (extChartAt I q).source from hu)
  rw [tangentCoordChange_def,(extChartAt I p).right_inv hz] at he
  exact he

end BoundaryArea.LC
