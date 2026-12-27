import BoundaryArea.PullCurvature
import BoundaryArea.Column

/-! 二参数变分与沿面向量场的坐标变换。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g k : E → Form E} {T : E → E} {x : E} {c W : ℝ × ℝ → E} {z : ℝ × ℝ}
    {m : ℕ} {e : Fin m → E} {t : ℝ}


def pushField (T : E → E) (c W : ℝ × ℝ → E) (z : ℝ × ℝ) :=
  fderiv ℝ T (c z) (W z)

omit [FiniteDimensional ℝ E] in
theorem pushField_diff (ht : ContDiffAt ℝ 2 T (c z))
    (hc : DifferentiableAt ℝ c z) (hw : DifferentiableAt ℝ W z) :
    DifferentiableAt ℝ (pushField T c W) z :=
  (((ht.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).comp z hc).clm_apply hw

theorem Pulls.parametric (hp : Pulls T g k (c z)) (hg : MetricAt g (c z))
    (hk : MetricAt k (T (c z))) (ht : ContDiffAt ℝ 2 T (c z))
    (hc : DifferentiableAt ℝ c z) (hw : DifferentiableAt ℝ W z) (i : ℝ × ℝ) :
    nabla k (fun y => T (c y)) i (pushField T c W) z =
      fderiv ℝ T (c z) (nabla g c i W z) := by
  have he := hp.connection hg hk ht (partialD i c z) (W z)
  rw [nabla,partialD_twice _ _ ht] at he
  have ha := (ht.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hb : DifferentiableAt ℝ (fun y => fderiv ℝ T (c y)) z := ha.comp z hc
  unfold pushField
  rw [nabla,partialD_apply i hb hw,partialD_comp i ha hc,
    partialD_comp i (ht.differentiableAt (by norm_num)) hc,nabla,map_add,← he]
  unfold partialD
  abel

theorem Pulls.straight (hp : Pulls T g k (c z)) (hg : MetricAt g (c z))
    (hk : MetricAt k (T (c z))) (ht : ContDiffAt ℝ 2 T (c z))
    (hc : ContDiffAt ℝ 2 c z)
    (h : nabla g c timeDir (partialD timeDir c) z = 0) :
    nabla k (fun y => T (c y)) timeDir (partialD timeDir (fun y => T (c y))) z = 0 := by
  have he : partialD timeDir (fun y => T (c y)) =ᶠ[𝓝 z] pushField T c (partialD timeDir c) := by
    filter_upwards [hc.eventually (by simp),hc.continuousAt.eventually (ht.eventually (by simp))]
      with y hy ht'
    exact partialD_comp timeDir (ht'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  rw [nabla_local he,hp.parametric hg hk ht (hc.differentiableAt (by norm_num))
    ((partialD_smooth timeDir hc).differentiableAt le_rfl),h,map_zero]

omit [FiniteDimensional ℝ E] in
theorem Pulls.ortho (hp : Pulls T g k x) (ho : Ortho (g x) e) :
    Ortho (k (T x)) (fun i => fderiv ℝ T x (e i)) := by
  intro i j
  exact (hp.self_of_nhds _ _).symm.trans (ho i j)

theorem Pulls.section_eq (hp : Pulls T g k x) (hg : MetricAt g x)
    (hk : MetricAt k (T x)) (ht : ContDiffAt ℝ 3 T x) (v : E) :
    sectionMatrix g x v e = sectionMatrix k (T x) (fderiv ℝ T x v) (fun i => fderiv ℝ T x (e i)) := by
  ext i j
  unfold sectionMatrix
  rw [hp.self_of_nhds _ _]
  exact congrArg (fun a => k (T x) a (fderiv ℝ T x (e i))) (hp.curvature hg hk ht (e j) v v).symm

end BoundaryArea.LC
