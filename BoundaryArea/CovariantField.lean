import BoundaryArea.FieldChart

/-! Levi-Civita 协变导数，输入为流形上的向量场，输出为实际切空间上的线性映射。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {p q x : M} {X : ∀ y : M, TangentSpace I y}

theorem field_derivative_change (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hs : SmoothFieldAt I X x) (u : E) :
    let z := extChartAt I p x
    let L := tangentCoordChange I p q x
    let T := extChartAt I q ∘ (extChartAt I p).symm
    fderivWithin ℝ (fieldIn I q X) (range I) (extChartAt I q x) (L u) =
      L (fderivWithin ℝ (fieldIn I p X) (range I) z u) +
      fderivWithin ℝ (fderivWithin ℝ T (range I)) (range I) z u (fieldIn I p X z) := by
  let z := extChartAt I p x
  let T := extChartAt I q ∘ (extChartAt I p).symm
  have hx : z ∈ range I := mem_range_self _
  have h₀ : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have h₁ := ((field_regular X hp hs).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular X hq hs).differentiableWithinAt le_rfl).hasFDerivWithinAt
  rw [← h₀] at h₂
  have h₃ : MapsTo T (range I) (range I) := fun _ _ => mem_range_self _
  have ha := h₂.comp z (hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩) h₃
  have hb := (change_smooth hp hq).fderivWithin_right (m:=2) I.uniqueDiffOn (by norm_num) hx
  have hd := ((hb.differentiableWithinAt (by norm_num)).hasFDerivWithinAt).clm_apply h₁
  have he := (ha.fderivWithin (I.uniqueDiffOn _ hx)).symm.trans
    (((field_germ X hp hq).fderivWithin_eq_of_mem (𝕜:=ℝ) hx).trans
      (hd.fderivWithin (I.uniqueDiffOn _ hx)))
  rw [h₀] at he
  exact congrArg (fun A : E →L[ℝ] E => A u) he

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

def nablaIn (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (p : M) (X : ∀ y : M, TangentSpace I y) (z : E) : E →L[ℝ] E :=
  fderivWithin ℝ (fieldIn I p X) (range I) z +
    (gammaOn (metricIn I p) (range I) z).flip (fieldIn I p X z)

def covariant (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (X : ∀ y : M, TangentSpace I y) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (liftAt I x x).toLinearMap.comp
    ((nablaIn I x X (extChartAt I x x)).toLinearMap.comp (coframe I x).toLinearEquiv.toLinearMap)

variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

theorem nabla_change (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source)
    (hs : SmoothFieldAt I X x) (u : E) :
    nablaIn I q X (extChartAt I q x) (tangentCoordChange I p q x u) =
      tangentCoordChange I p q x (nablaIn I p X (extChartAt I p x) u) := by
  have he := field_derivative_change hp hq hs u
  have hc := connection_change_on hp hq u (fieldIn I p X (extChartAt I p x))
  dsimp only at he hc
  simp only [nablaIn,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply]
  rw [field_change X hp hq,he,add_assoc,hc,map_add]

theorem covariant_in_chart (hp : x ∈ (extChartAt I p).source) (hs : SmoothFieldAt I X x)
    (u : E) : covariant I X x (liftAt I p x u) =
      liftAt I p x (nablaIn I p X (extChartAt I p x) u) := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hl : coframe I x (liftAt I p x u) = tangentCoordChange I p x x u := by
    rw [← lift_change hp hx]
    exact (coframe I x).apply_symm_apply _
  change liftAt I x x (nablaIn I x X (extChartAt I x x) (coframe I x (liftAt I p x u))) = _
  rw [hl,nabla_change hp hx hs,lift_change hp hx]

end BoundaryArea.LC
