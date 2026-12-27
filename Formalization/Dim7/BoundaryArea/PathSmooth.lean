import BoundaryArea.PathLinear

/-! 逐点复合保持任意有限阶及无穷阶光滑性。无需假定向量场全局光滑。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linear_after {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : WithTop ℕ∞} {x : X} {f : X → Y} (h : ContDiffAt ℝ n f x) (L : Y →L[ℝ] Z) :
    ContDiffAt ℝ n (fun t => L (f t)) x :=
  L.contDiff.comp_contDiffAt x h

variable {u : Arc E} {f : E → F}

theorem path_strict (h : ∀ s, ContDiffAt ℝ 1 f (u s)) :
    HasStrictFDerivAt (applyPath f) ((liftOp (E:=E) (F:=F)) (applyPath (fderiv ℝ f) u)) u := by
  let A := applyPath (fderiv ℝ f) u
  have ha : ∀ s, HasStrictFDerivAt f (A s) (u s) := by
    intro s
    have hd (r) := ((h r).fderiv_right (m:=0) (by norm_num)).continuousAt
    rw [show A s = fderiv ℝ f (u s) from path_apply hd s]
    exact (h s).hasStrictFDerivAt le_rfl
  have hc : ∀ᶠ v in 𝓝 u, ∀ s, ContinuousAt f (v s) :=
    path_near fun r => ((h r).eventually (by simp)).mono fun _ hh => hh.continuousAt
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [strict_uniform ha hε,(continuous_fst.tendsto (u,u)).eventually hc,
    (continuous_snd.tendsto (u,u)).eventually hc] with p hp hv hw
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro s
  change ‖applyPath f p.1 s - applyPath f p.2 s - A s (p.1 s - p.2 s)‖ ≤ _
  rw [path_apply hv,path_apply hw]
  exact (hp s).trans (mul_le_mul_of_nonneg_left ((p.1 - p.2).norm_coe_le_norm s) hε.le)

theorem path_smooth_nat (n : ℕ) (h : ∀ s, ContDiffAt ℝ n f (u s)) :
    ContDiffAt ℝ n (applyPath f) u := by
  induction n generalizing F with
  | zero =>
    have ht : ∀ᶠ v in 𝓝 u, ∀ s, ContDiffAt ℝ 0 f (v s) :=
      path_near fun s => (h s).eventually (by simp)
    exact contDiffAt_zero.mpr ⟨_,ht,fun v hv => (path_continuous (u:=v) (f:=f)
      (fun s => ((hv s).eventually (by simp)).mono fun _ hh => hh.continuousAt)).continuousWithinAt⟩
  | succ n ih =>
    have hf (s) : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f (u s) := by
      simpa only [Nat.cast_succ] using h s
    have hd : ContDiffAt ℝ n (applyPath (fderiv ℝ f)) u :=
      ih fun s => (hf s).fderiv_right (m:=n) le_rfl
    have ht : ∀ᶠ v in 𝓝 u, ∀ s, ContDiffAt ℝ 1 f (v s) :=
      path_near fun s => ((hf s).of_le (show (1 : WithTop ℕ∞) ≤ n+1 by simp)).eventually (by simp)
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun v => (liftOp (E:=E) (F:=F)) (applyPath (fderiv ℝ f) v),⟨_,ht,fun v hv => (path_strict (u:=v) (f:=f) hv).hasFDerivAt⟩,
      linear_after (Z:=Arc E →L[ℝ] Arc F) hd (liftOp (E:=E) (F:=F))⟩

theorem path_smooth (h : ∀ s, ContDiffAt ℝ ∞ f (u s)) : ContDiffAt ℝ ∞ (applyPath f) u :=
  contDiffAt_infty.mpr fun n => path_smooth_nat n fun s => contDiffAt_infty.mp (h s) n

end BoundaryArea.LC.IVP
