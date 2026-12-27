import BoundaryArea.Parametric

/-! # 二参数变分的协变导数交换及 Jacobi 方程
不指定变分场的二阶方程。由测地线族的方程求导得到。 -/
noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : P} {g : E → Form E} {c W : P → E}

theorem nabla_smooth (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z)
    (hw : ContDiffAt ℝ 1 W z) (i : P) : ContinuousAt (nabla g c i W) z := by
  have ha := (h.regular.continuousAt.comp hc.continuousAt)
  have h₁ := (hw.fderiv_right (m:=0) (by simp)).continuousAt
  exact (h₁.clm_apply continuousAt_const).add
    ((ha.clm_apply (partialD_smooth i hc).continuousAt).clm_apply hw.continuousAt)

theorem nabla_diff (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z)
    (hw : ContDiffAt ℝ 2 W z) (i : P) : ContDiffAt ℝ 1 (nabla g c i W) z := by
  have ha := h.regular.comp z (hc.of_le (by norm_num))
  exact (partialD_smooth i hw).add
    ((ha.clm_apply (partialD_smooth i hc)).clm_apply (hw.of_le (by norm_num)))

theorem second_expansion (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z)
    (hw : ContDiffAt ℝ 2 W z) (i j : P) :
    nabla g c i (nabla g c j W) z =
      secondAlong (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (partialD j c z) (W z) (partialD i (partialD j c) z)
        (partialD i W z) (partialD j W z) (partialD i (partialD j W) z) := by
  have hA := h.regular.differentiableAt le_rfl
  have hF := hc.differentiableAt (by norm_num)
  have hW := hw.differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ (fun x => gamma g (c x)) z := hA.comp z hF
  have hC := (partialD_smooth j hc).differentiableAt le_rfl
  have hD := (partialD_smooth j hw).differentiableAt le_rfl
  have hG := hB.clm_apply hC
  unfold nabla
  rw [partialD_add i hD (hG.clm_apply hW), partialD_apply i hG hW,
    partialD_apply i hB hC,partialD_comp i hA hF,add_apply]
  rfl

theorem nabla_commute (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z)
    (hw : ContDiffAt ℝ 2 W z) (i j : P) :
    nabla g c i (nabla g c j W) z - nabla g c j (nabla g c i W) z =
      curvatureForm (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (partialD j c z) (W z) := by
  rw [second_expansion h hc hw i j,second_expansion h hc hw j i,
    mixed j i hc,mixed j i hw]
  exact commute _ _ _ _ _ _ _ _ _

omit [FiniteDimensional ℝ E] in
theorem nabla_local {U V : P → E} (he : U =ᶠ[𝓝 z] V) (g : E → Form E)
    (c : P → E) (i : P) : nabla g c i U z = nabla g c i V z := by
  simp only [nabla,partialD,he.eq_of_nhds,he.fderiv_eq]

omit [FiniteDimensional ℝ E] in
theorem partialD_two (i : P) (h : ContDiffAt ℝ 3 c z) :
    ContDiffAt ℝ 2 (partialD i c) z :=
  (h.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

theorem jacobi (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 3 c z) (i j : P)
    (hgeo : ∀ᶠ y in 𝓝 z, nabla g c j (partialD j c) y = 0) :
    nabla g c j (nabla g c j (partialD i c)) z +
      curvatureForm (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (partialD j c z) (partialD j c z) = 0 := by
  have h₂ : ContDiffAt ℝ 2 c z := hc.of_le (by norm_num)
  have he : nabla g c i (partialD j c) =ᶠ[𝓝 z] nabla g c j (partialD i c) := by
    filter_upwards [hc.continuousAt.eventually h.eventually,h₂.eventually (by simp)] with y hy ky
    exact exchange hy ky i j
  have hz : nabla g c i (fun _ => 0) z = 0 := by simp [nabla,partialD]
  have hk := nabla_commute h h₂ (partialD_two j hc) i j
  rw [nabla_local he g c j,nabla_local (V:=fun _ => 0) hgeo g c i,hz] at hk
  rw [← hk]
  abel

end BoundaryArea.LC
