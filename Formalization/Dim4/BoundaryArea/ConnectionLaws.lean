import BoundaryArea.CovariantField

/-! 流形向量场上的实线性与 Leibniz 法则。标量微分与 Mathlib 的 mfderiv 核对。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {x : M} {X Y : ∀ y : M, TangentSpace I y}

theorem covariant_formula (X : ∀ y : M, TangentSpace I y) (v : TangentSpace I x) :
    let z := extChartAt I x x
    let u := coframe I x v
    covariant I X x v = liftAt I x x
      (fderivWithin ℝ (fieldIn I x X) (range I) z u +
        gammaOn (metricIn I x) (range I) z u (fieldIn I x X z)) := rfl

theorem covariant_add (hx : SmoothFieldAt I X x) (hy : SmoothFieldAt I Y x)
    (v : TangentSpace I x) :
    covariant I (fun y => X y + Y y) x v = covariant I X x v + covariant I Y x v := by
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  have he : fieldIn I x (fun y => X y + Y y) = fieldIn I x X + fieldIn I x Y := by
    ext z
    simp only [fieldIn,map_add,Pi.add_apply]
  have h₁ := ((field_regular X hp hx).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular Y hp hy).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have hd := (h₁.add h₂).fderivWithin (I.uniqueDiffOn _ hz)
  simp only [covariant_formula,he,hd,add_apply,Pi.add_apply,map_add]
  abel

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem center_vector (v : TangentSpace I x) :
    coframe I x v = (show E from v) := by
  have hp : x ∈ (chartAt H x).source := mem_chart_source _ _
  rw [coframe,Trivialization.coe_continuousLinearEquivAt_eq]
  unfold trivAt
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp]
  exact tangentCoordChange_self (I:=I) (v:=(show E from v)) (mem_extChartAt_source x)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem scalar_derivative {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 1 f x) (v : TangentSpace I x) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x)
      (coframe I x v) = (show ℝ from mfderiv I 𝓘(ℝ,ℝ) f x v) := by
  rw [center_vector,mfderiv,if_pos (hf.mdifferentiableAt le_rfl)]
  rfl

theorem covariant_leibniz {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 1 f x)
    (hx : SmoothFieldAt I X x) (v : TangentSpace I x) :
    covariant I (fun y => f y • X y) x v =
      (show ℝ from mfderiv I 𝓘(ℝ,ℝ) f x v) • X x + f x • covariant I X x v := by
  let F := f ∘ (extChartAt I x).symm
  let z := extChartAt I x x
  have hp : x ∈ (extChartAt I x).source := mem_extChartAt_source _
  have hz : z ∈ range I := mem_range_self _
  have hF : ContDiffWithinAt ℝ 1 F (range I) z := (contMDiffAt_iff.mp hf).2
  have he : fieldIn I x (fun y => f y • X y) = F • fieldIn I x X := by
    ext y
    change fieldIn I x (fun y => f y • X y) y = F y • fieldIn I x X y
    simp only [fieldIn,map_smul,F,Function.comp_apply]
  have h₁ := (hF.differentiableWithinAt le_rfl).hasFDerivWithinAt
  have h₂ := ((field_regular X hp hx).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have hd := (h₁.smul h₂).fderivWithin (I.uniqueDiffOn _ hz)
  have hv : F (extChartAt I x x) = f x := by simp only [F,Function.comp_apply,(extChartAt I x).left_inv hp]
  unfold z at hd
  have hf' := scalar_derivative hf v
  change fderivWithin ℝ F _ _ _ = _ at hf'
  have hsm (y : E) : (F • fieldIn I x X) y = F y • fieldIn I x X y := rfl
  simp only [covariant_formula,he,hd,hsm,hv,add_apply,smul_apply,smulRight_apply,
    hf',map_add,map_smul,field_lift X hp,smul_add]
  abel

end BoundaryArea.LC
