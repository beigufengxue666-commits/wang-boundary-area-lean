import Eight.Field
import BoundaryArea.ChartMetric

/-! 从度量逆映射构造梯度，并用相容性证明协变 Hessian 的对称性。 -/
noncomputable section
open ContinuousLinearMap Set Filter Topology
namespace BoundaryArea.Neumann
open LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {g : E → Form E} {u : E → ℝ} {x : E}

def grad (g : E → Form E) (u : E → ℝ) (x : E) :=
  (g x).inverse (fderiv ℝ u x)

theorem grad_eq (hg : Positive (g x)) : g x (grad g u x) = fderiv ℝ u x := by
  obtain ⟨e,he⟩ := hg.equiv
  unfold grad
  rw [he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem grad_regular (hg : MetricAt g x) (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 2 (grad g u) x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := hg.pos.equiv
  have ha : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  exact (ha.comp x hg.smooth).clm_apply (hu.fderiv_right (by norm_num))

set_option maxHeartbeats 900000 in
theorem hessian_value (hg : MetricAt g x) (hu : ContDiffAt ℝ 3 u x) (v w : E) :
    g x (field (gamma g) (grad g u) x v) w =
    fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ u x (gamma g x v w) := by
  let Y := grad g u
  have hy := ((grad_regular hg hu).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := ((hg.smooth.differentiableAt (by norm_num)).hasFDerivAt).clm_apply hy
  have eq : fderiv ℝ u =ᶠ[𝓝 x] (fun y => g y (Y y)) := hg.positive.mono
    fun y hp => (grad_eq hp).symm
  have h₂ := (h₁.congr_of_eventuallyEq eq).fderiv
  have he := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) h₂
  change fderiv ℝ (fderiv ℝ u) x v w =
    g x (fderiv ℝ Y x v) w + fderiv ℝ g x v (Y x) w at he
  rw [hg.rule] at he
  have h₀ : g x (Y x) = fderiv ℝ u x := grad_eq hg.pos
  rw [h₀] at he
  change g x (fderiv ℝ Y x v + gamma g x v (Y x)) w = _
  rw [map_add,add_apply,he]
  ring

theorem hessian_symmetric (hg : MetricAt g x) (hu : ContDiffAt ℝ 3 u x) (v w : E) :
    g x v (field (gamma g) (grad g u) x w) =
      g x (field (gamma g) (grad g u) x v) w := by
  rw [hg.pos.symm v, hessian_value hg hu, hessian_value hg hu,
    hu.isSymmSndFDerivAt (by simp; norm_num) w v,hg.symm w v]

theorem gradient_reilly (p q : Frame ι E) (hg : MetricAt g x) (hu : ContDiffAt ℝ 3 u x)
    (hq : ∀ i v, q.a i v = g x (q.e i) v)
    (hr : 0 ≤ q.tr (radialOp (gamma g x) (fderiv ℝ (gamma g) x) (grad g u x))) :
    divAt p (gamma g) (current p (gamma g) (grad g u)) x ≤
      (divAt p (gamma g) (grad g u) x)^2 :=
  reilly_le p (hg.regular.differentiableAt le_rfl) hg.symm (grad_regular hg hu)
    hg.pos q hq (hessian_symmetric hg hu) hr

end BoundaryArea.Neumann
end
