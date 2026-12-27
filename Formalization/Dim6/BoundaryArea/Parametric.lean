import BoundaryArea.ChartMetric
import BoundaryArea.CurvatureForm

/-! 参数域可取任意赋范空间。两个固定参数方向 i,j 对应变分与时间。 -/
noncomputable section
set_option maxHeartbeats 800000
open ContinuousLinearMap Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : P} {g : E → Form E} {c W : P → E}

def partialD (i : P) (W : P → E) (z : P) := fderiv ℝ W z i

def nabla (g : E → Form E) (c : P → E) (i : P) (W : P → E) (z : P) :=
  partialD i W z + gamma g (c z) (partialD i c z) (W z)

theorem partialD_add (i : P) {U V : P → E} (h : DifferentiableAt ℝ U z)
    (k : DifferentiableAt ℝ V z) :
    partialD i (fun x => U x + V x) z = partialD i U z + partialD i V z := by
  exact congrArg (fun A : P →L[ℝ] E => A i) (h.hasFDerivAt.add k.hasFDerivAt).fderiv

theorem partialD_apply (i : P) {A : P → E →L[ℝ] F} (h : DifferentiableAt ℝ A z)
    (k : DifferentiableAt ℝ W z) :
    partialD i (fun x => A x (W x)) z = partialD i A z (W z) + A z (partialD i W z) := by
  rw [add_comm]
  exact congrArg (fun L : P →L[ℝ] F => L i) (h.hasFDerivAt.clm_apply k.hasFDerivAt).fderiv

theorem partialD_comp (i : P) {A : E → F} (h : DifferentiableAt ℝ A (c z))
    (k : DifferentiableAt ℝ c z) :
    partialD i (fun x => A (c x)) z = fderiv ℝ A (c z) (partialD i c z) := by
  exact congrArg (fun L : P →L[ℝ] F => L i) (h.hasFDerivAt.comp z k.hasFDerivAt).fderiv

theorem partialD_smooth (i : P) (h : ContDiffAt ℝ 2 c z) :
    ContDiffAt ℝ 1 (partialD i c) z :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

theorem partialD_twice (i j : P) (h : ContDiffAt ℝ 2 c z) :
    partialD i (partialD j c) z = fderiv ℝ (fderiv ℝ c) z i j := by
  have d := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have e := (d.clm_apply (hasFDerivAt_const j z)).fderiv
  simpa [partialD] using congrArg (fun L : P →L[ℝ] E => L i) e

theorem mixed (i j : P) (h : ContDiffAt ℝ 2 c z) :
    partialD i (partialD j c) z = partialD j (partialD i c) z := by
  rw [partialD_twice i j h,partialD_twice j i h]
  exact h.isSymmSndFDerivAt (by simp) i j

theorem exchange (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z) (i j : P) :
    nabla g c i (partialD j c) z = nabla g c j (partialD i c) z := by
  rw [nabla,nabla,mixed i j hc,h.symm]

end BoundaryArea.LC
