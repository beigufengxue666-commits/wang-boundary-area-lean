import BoundaryArea.ParamJacobi

/-! 从度量的导数和协变导数交换式计算真实的能量密度变分。
所用能量密度为速度的模平方，未除以 2。 -/
noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : P} {g : E → Form E} {c X Y : P → E}

def pairing (g : E → Form E) (c X Y : P → E) (z : P) := g (c z) (X z) (Y z)

omit [FiniteDimensional ℝ E] in
theorem pairing_diff (h : MetricAt g (c z)) (hc : DifferentiableAt ℝ c z)
    (hx : DifferentiableAt ℝ X z) (hy : DifferentiableAt ℝ Y z) :
    DifferentiableAt ℝ (pairing g c X Y) z :=
  (((h.smooth.differentiableAt (by norm_num)).comp z hc).clm_apply hx).clm_apply hy

theorem pairing_rule (h : MetricAt g (c z)) (hc : DifferentiableAt ℝ c z)
    (hx : DifferentiableAt ℝ X z) (hy : DifferentiableAt ℝ Y z) (i : P) :
    partialD i (pairing g c X Y) z =
      g (c z) (nabla g c i X z) (Y z) + g (c z) (X z) (nabla g c i Y z) := by
  have ha := h.smooth.differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ (fun x => g (c x)) z := ha.comp z hc
  unfold pairing
  rw [partialD_apply i (hb.clm_apply hx) hy,partialD_apply i hb hx,
    partialD_comp i ha hc,add_apply,h.rule]
  simp only [nabla,map_add,add_apply]
  ring

theorem first_energy (h : MetricAt g (c z)) (hc : DifferentiableAt ℝ c z)
    (hx : DifferentiableAt ℝ X z) (i : P) :
    partialD i (pairing g c X X) z =
      g (c z) (nabla g c i X z) (X z) + g (c z) (nabla g c i X z) (X z) := by
  rw [pairing_rule h hc hx hx,h.pos.symm (X z)]

theorem second_energy (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z)
    (hx : ContDiffAt ℝ 2 X z) (i : P) :
    partialD i (partialD i (pairing g c X X)) z =
      2 * (g (c z) (nabla g c i (nabla g c i X) z) (X z) +
           g (c z) (nabla g c i X z) (nabla g c i X z)) := by
  let q := pairing g c (nabla g c i X) X
  have he : partialD i (pairing g c X X) =ᶠ[𝓝 z] fun y => q y + q y := by
    filter_upwards [hc.continuousAt.eventually h.eventually,
      hc.eventually (by simp),hx.eventually (by simp)] with y hy h₁ h₂
    exact first_energy hy (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)) i
  have a := hc.differentiableAt (by norm_num)
  have b := (nabla_diff h hc hx i).differentiableAt le_rfl
  have d := hx.differentiableAt (by norm_num)
  have hq := pairing_diff h a b d
  have hk : partialD i (partialD i (pairing g c X X)) z =
      partialD i (fun y => q y + q y) z := congrArg (fun L : P →L[ℝ] ℝ => L i) he.fderiv_eq
  rw [hk,partialD_add i hq hq,two_mul]
  exact congrArg (fun a : ℝ => a+a) (pairing_rule h a b d i)

theorem energy_accel (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 3 c z) (i j : P) :
    nabla g c i (nabla g c i (partialD j c)) z =
      curvatureForm (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (partialD j c z) (partialD i c z) +
      nabla g c j (nabla g c i (partialD i c)) z := by
  have h₂ : ContDiffAt ℝ 2 c z := hc.of_le (by norm_num)
  have he : nabla g c i (partialD j c) =ᶠ[𝓝 z] nabla g c j (partialD i c) := by
    filter_upwards [hc.continuousAt.eventually h.eventually,h₂.eventually (by simp)] with y hy ky
    exact exchange hy ky i j
  rw [nabla_local he g c i]
  exact sub_eq_iff_eq_add.mp (nabla_commute h h₂ (partialD_two i hc) i j)

end BoundaryArea.LC
