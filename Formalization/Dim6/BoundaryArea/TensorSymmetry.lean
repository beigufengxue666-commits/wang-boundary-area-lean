import BoundaryArea.ParamEnergy

/-! 由二参数协变导数交换式及度量乘积法则证明曲率反对称。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} [FiniteDimensional ℝ E]

def tensor (g : E → Form E) (x : E) : Three E :=
  curvatureForm (gamma g x) (fderiv ℝ (gamma g) x)

theorem MetricAt.Bsym (h : MetricAt g x) (u v w : E) :
    fderiv ℝ (gamma g) x u v w = fderiv ℝ (gamma g) x u w v := by
  have ha := h.regular.differentiableAt le_rfl
  have hd (r s : E) : partialD u (fun t => gamma g t r s) x =
      fderiv ℝ (gamma g) x u r s := by
    have hv := differentiableAt_const (𝕜:=ℝ) (x:=x) (c:=r)
    have hw := differentiableAt_const (𝕜:=ℝ) (x:=x) (c:=s)
    rw [partialD_apply u (ha.clm_apply hv) hw,partialD_apply u ha hv]
    simp [partialD]
  have he : (fun t => gamma g t v w) =ᶠ[𝓝 x] (fun t => gamma g t w v) :=
    h.eventually.mono fun _ ht => ht.symm v w
  rw [← hd,← hd]
  exact congrArg (fun A : E →L[ℝ] E => A u) he.fderiv_eq

theorem MetricAt.double_rule (h : MetricAt g x) (u v w z : E) :
    partialD u (partialD v (fun y => g y w z)) x =
      g x (nabla g id u (nabla g id v (fun _ => w)) x) z +
      g x (nabla g id v (fun _ => w) x) (nabla g id u (fun _ => z) x) +
      (g x (nabla g id u (fun _ => w) x) (nabla g id v (fun _ => z) x) +
      g x w (nabla g id u (nabla g id v (fun _ => z)) x)) := by
  let W := fun _ : E => w
  let Z := fun _ : E => z
  have he : partialD v (fun y => g y w z) =ᶠ[𝓝 x] fun y =>
      pairing g id (nabla g id v W) Z y + pairing g id W (nabla g id v Z) y := by
    filter_upwards [h.eventually] with y hy
    exact pairing_rule (c:=id) (X:=W) (Y:=Z) (z:=y) hy differentiableAt_id
      (differentiableAt_const w) (differentiableAt_const z) v
  have hw : DifferentiableAt ℝ W x := differentiableAt_const w
  have hz : DifferentiableAt ℝ Z x := differentiableAt_const z
  have ha := (nabla_diff (c:=id) (z:=x) (W:=W) h contDiffAt_id contDiffAt_const v).differentiableAt le_rfl
  have hb := (nabla_diff (c:=id) (z:=x) (W:=Z) h contDiffAt_id contDiffAt_const v).differentiableAt le_rfl
  have a := pairing_diff (c:=id) (z:=x) h differentiableAt_id ha hz
  have b := pairing_diff (c:=id) (z:=x) h differentiableAt_id hw hb
  refine (congrArg (fun A : E →L[ℝ] ℝ => A u) he.fderiv_eq).trans ?_
  exact (partialD_add u a b).trans (congrArg₂ (· + ·)
    (pairing_rule (c:=id) (z:=x) h differentiableAt_id ha hz u)
    (pairing_rule (c:=id) (z:=x) h differentiableAt_id hw hb u))

theorem MetricAt.tensor_skew (h : MetricAt g x) (u v w z : E) :
    g x (tensor g x u v w) z + g x w (tensor g x u v z) = 0 := by
  have hd (a : E) : partialD a (id : E → E) x = a := by simp [partialD]
  have he (a : E) : nabla g id u (nabla g id v (fun _ => a)) x -
      nabla g id v (nabla g id u (fun _ => a)) x = tensor g x u v a := by
    have ht := nabla_commute (c:=id) (z:=x) (W:=fun _ => a) h contDiffAt_id contDiffAt_const u v
    rw [hd,hd] at ht
    exact ht
  have hf : ContDiffAt ℝ 2 (fun y => g y w z) x :=
    (h.smooth.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hm := mixed u v hf
  rw [h.double_rule u v w z,h.double_rule v u w z] at hm
  rw [← he w,← he z,map_sub,sub_apply,map_sub]
  linarith only [hm]

theorem MetricAt.radial_sym (h : MetricAt g x) (u v w : E) :
    g x (tensor g x u v v) w = g x (tensor g x w v v) u :=
  symmetric_radial _ _ _ h.pos h.symm h.Bsym h.tensor_skew u v w

end BoundaryArea.LC
