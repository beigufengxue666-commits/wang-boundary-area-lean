import BoundaryArea.WallStretch

/-! 延拓的微分分解为切向部分和法向部分。后者的系数多乘一个法向伸缩因子。 -/
noncomputable section
set_option maxHeartbeats 1900000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.Wall
variable {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E →L[ℝ] ℝ} {b : E} {x : E} {a w : ι → ℝ} {f : E → F}

open ContinuousLinearMap
variable {n : ℕ} {D : E → E →L[ℝ] F}

def gluedD (h : E →L[ℝ] ℝ) (b : E) (a w : ι → ℝ) (D : E → E →L[ℝ] F) (x : E) :=
  (prolong h b a w D x).comp (ContinuousLinearMap.id ℝ E - h.smulRight b) +
    (prolong h b a (fun i => w i * a i) D x).comp (h.smulRight b)

theorem glued_pos (hx : x ∈ pos h) (b : E) (a w : ι → ℝ) (D : E → E →L[ℝ] F) :
    gluedD h b a w D x = D x := by
  rw [gluedD,inside b a w D hx,inside b a _ D hx]
  ext u
  simp only [add_apply,comp_apply,sub_apply,id_apply,map_sub,sub_add_cancel]

theorem glued_neg (hw : Moments a w (n+1)) (hx : x ∈ neg h) (b : E)
    (D : E → E →L[ℝ] F) :
    gluedD h b a w D x =
      ∑ i, w i • (D (stretch h b (a i) x)).comp (stretch h b (a i)) := by
  rw [gluedD,outside hw b D hx,outside hw.shift b D hx]
  ext u
  simp only [add_apply,comp_apply,sum_apply,smul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let L := D (stretch h b (a i) x)
  let v := (h.smulRight b) u
  change w i • L (u-v) + (w i * a i) • L v = w i • L ((u-v) + a i • v)
  rw [map_add,map_smul,smul_add,mul_smul]

theorem join_diff {L : E →L[ℝ] F} (hp : x ∈ pos h → HasFDerivWithinAt f L (pos h) x)
    (hm : x ∈ neg h → HasFDerivWithinAt f L (neg h) x) : HasFDerivAt f L x := by
  rcases lt_trichotomy 0 (h x) with h₁|h₁|h₁
  · exact (hp h₁.le).hasFDerivAt (h.continuous.continuousAt.eventually
      (eventually_gt_nhds h₁) |>.mono fun _ h' => h'.le)
  · rw [← hasFDerivWithinAt_univ,← both h]
    exact (hp h₁.le).union (hm h₁.ge)
  · exact (hm h₁.le).hasFDerivAt (h.continuous.continuousAt.eventually
      (eventually_lt_nhds h₁) |>.mono fun _ h' => h'.le)

end BoundaryArea.LC.Wall
