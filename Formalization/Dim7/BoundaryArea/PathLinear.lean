import BoundaryArea.PathUniform

/-! 曲线空间上逐点复合的 Fréchet 导数。用紧性把严格导数的误差估计统一到所有时刻。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def act (A : Arc (E →L[ℝ] F)) : Arc E →L[ℝ] Arc F :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => A s (u s), A.continuous.clm_apply u.continuous⟩
      map_add' := by intro a b; ext s; exact map_add (A s) (a s) (b s)
      map_smul' := by intro c a; ext s; exact map_smul (A s) c (a s) }
    ‖A‖ (by
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro s
      exact ((A s).le_of_opNorm_le (A.norm_coe_le_norm s) (u s)).trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) (norm_nonneg A)))

def liftOp : Arc (E →L[ℝ] F) →L[ℝ] Arc E →L[ℝ] Arc F :=
  LinearMap.mkContinuous
    { toFun := fun A : Arc (E →L[ℝ] F) => act A
      map_add' := by intro A B; ext u s; rfl
      map_smul' := by intro c A; ext u s; rfl }
    1 (by
      intro A
      rw [one_mul]
      refine (act A).opNorm_le_bound (norm_nonneg A) ?_
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro s
      exact ((A s).le_of_opNorm_le (A.norm_coe_le_norm s) (u s)).trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) (norm_nonneg A)))

theorem strict_uniform {u : Arc E} {f : E → F} {A : Arc (E →L[ℝ] F)}
    (h : ∀ s, HasStrictFDerivAt f (A s) (u s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Arc E × Arc E in 𝓝 (u,u), ∀ s : Time,
      ‖f (p.1 s) - f (p.2 s) - A s (p.1 s - p.2 s)‖ ≤ ε * ‖p.1 s - p.2 s‖ := by
  apply path_all
  intro s
  have H := (Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp (h s))) (half_pos hε)
  have he : Continuous (fun z : (Arc E × Arc E) × Time => (z.1.1 z.2,z.1.2 z.2)) := by
    exact (continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd)
  have hk : Continuous (fun z : (Arc E × Arc E) × Time => ‖A s - A z.2‖) :=
    (continuous_const.sub (A.continuous.comp continuous_snd)).norm
  have h' := hk.continuousAt (x:=((u,u),s))
  have hb : ∀ᶠ z : (Arc E × Arc E) × Time in 𝓝 ((u,u),s), ‖A s - A z.2‖ < ε/2 :=
    h'.eventually (eventually_lt_nhds (show ‖A s - A s‖ < ε/2 by simpa using half_pos hε))
  filter_upwards [(he.tendsto ((u,u),s)).eventually H,hb] with z hz ha
  let v := z.1.1 z.2 - z.1.2 z.2
  let w := f (z.1.1 z.2) - f (z.1.2 z.2)
  change ‖w - A s v‖ ≤ ε/2 * ‖v‖ at hz
  change ‖w - A z.2 v‖ ≤ ε * ‖v‖
  have ht := (A s - A z.2).le_of_opNorm_le ha.le v
  rw [show w - A z.2 v = (w - A s v) + (A s - A z.2) v by
    rw [ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hz ht).trans (by linarith))

end BoundaryArea.LC.IVP
