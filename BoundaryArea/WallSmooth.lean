import BoundaryArea.WallContinuous
import BoundaryArea.WallDerivative

/-! 任意有限阶半空间延拓，逐阶检查界面上的导数。 -/
noncomputable section
set_option maxHeartbeats 1900000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.Wall
universe u
variable {ι : Type*} [Fintype ι] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E →L[ℝ] ℝ} {b : E} {x : E} {a w : ι → ℝ} {f : E → F}

variable {n : ℕ}

theorem prolong_diff (hw : Moments a w (n+1)) (ha : ∀ i, a i ≤ 0)
    (hb : h b = 1) (hx : h x = 0) {D : E → E →L[ℝ] F}
    (hf : ∀ᶠ y in 𝓝[pos h] x, HasFDerivWithinAt f (D y) (pos h) y) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (prolong h b a w f) (gluedD h b a w D y) y := by
  filter_upwards [two_sides ha hb hx hf] with y hy
  apply join_diff (h:=h)
  · intro hp
    rw [glued_pos hp]
    exact (hy.1 hp).congr' (fun _ hz => inside b a w f hz) hp
  · intro hm
    rw [glued_neg hw hm b D]
    have H (i : ι) : HasFDerivWithinAt (fun z => w i • f (stretch h b (a i) z))
        (w i • (D (stretch h b (a i) y)).comp (stretch h b (a i))) (neg h) y :=
      ((hy.2 hm i).comp y (stretch h b (a i)).hasFDerivWithinAt
        (stretch_maps hb (ha i))).const_smul _
    exact (HasFDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => H i)).congr'
      (fun _ hz => outside hw b f hz) hm

theorem prolong_smooth (hu : UniqueDiffOn ℝ (pos h)) (ha : ∀ i, a i ≤ 0)
    (hb : h b = 1) (hx : h x = 0) (hw : Moments a w n)
    (hf : ContDiffWithinAt ℝ n f (pos h) x) :
    ContDiffAt ℝ n (prolong h b a w f) x := by
  have hm : x ∈ pos h := hx.ge
  induction n generalizing F w with
  | zero =>
    have he : ∀ᶠ y in 𝓝[pos h] x, ContinuousWithinAt f (pos h) y :=
      ((hf.eventually (by simp)).filter_mono
        (nhdsWithin_mono x (subset_insert x (pos h)))).mono fun _ h' => h'.continuousWithinAt
    have ht := prolong_cont hw ha hb hx he
    exact contDiffAt_zero.mpr ⟨_,ht,fun _ h' => h'.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    let D := fderivWithin ℝ f (pos h)
    have hs : ContDiffWithinAt ℝ n D (pos h) x :=
      hf.fderivWithin_right hu le_rfl hm
    have hd : ∀ᶠ y in 𝓝[pos h] x, HasFDerivWithinAt f (D y) (pos h) y := by
      filter_upwards [(hf.eventually (by simp)).filter_mono
        (nhdsWithin_mono x (subset_insert x (pos h)))] with y hy
      exact (hy.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have he := prolong_diff hw ha hb hx hd
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨gluedD h b a w D,⟨_,he,fun _ h' => h'⟩,?_⟩
    exact ((ih hw.lower hs).clm_comp contDiffAt_const).add
      ((ih hw.shift hs).clm_comp contDiffAt_const)

end BoundaryArea.LC.Wall
