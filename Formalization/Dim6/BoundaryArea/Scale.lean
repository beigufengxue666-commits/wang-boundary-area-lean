import BoundaryArea.BallModel
/-! # 恢复原尺度。由距离缩放直接推出 Hausdorff 面积缩放，等距也同时搬回。 -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace BoundaryArea.Rigidity
variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] [MetricSpace Z] {k : ℝ} {c : E}

def RoundAt (O : Set Z) (x : E) (r : ℝ) : Prop :=
  ∃ e : Z ≃ᵢ closedBall x r, ∀ z, z ∈ O ↔ (e z : E) ∈ ball x r

/-- 将半径 1/k、球心为 0 的模型球对应到半径 1、球心为 c 的球。 -/
def model (c : E) (hk : 0 < k) :
    closedBall (0:E) (1/k) ≃ closedBall c 1 where
  toFun x := ⟨c + k • (x:E), by
    have hx : ‖(x:E)‖ ≤ 1/k := by simpa [mem_closedBall] using x.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk.le]
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp hx⟩
  invFun x := ⟨k⁻¹ • ((x:E)-c), by
    have hx : ‖(x:E)-c‖ ≤ 1 := by rw [← dist_eq_norm]; exact x.property
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le,
      one_div]
    exact mul_le_of_le_one_right (inv_pos.mpr hk).le hx⟩
  left_inv x := by
    apply Subtype.ext
    exact (show k⁻¹ • (c + k • (x:E) - c) = (x:E) by
      rw [add_sub_cancel_left,inv_smul_smul₀ hk.ne'])
  right_inv x := by
    apply Subtype.ext
    exact (show c + k • (k⁻¹ • ((x:E)-c)) = (x:E) by
      rw [smul_inv_smul₀ hk.ne',add_sub_cancel])

theorem model_dist (hk : 0 < k) (x y : closedBall (0:E) (1/k)) :
    dist (model c hk x) (model c hk y) = k * dist x y := by
  change dist (c+k • (x:E)) (c+k • (y:E)) = k * dist (x:E) (y:E)
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hk.le,dist_eq_norm]

theorem model_mem (hk : 0 < k) (x : closedBall (0:E) (1/k)) :
    (model c hk x : E) ∈ ball c 1 ↔ (x:E) ∈ ball (0:E) (1/k) := by
  change dist (c+k • (x:E)) c < 1 ↔ dist (x:E) 0 < 1/k
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk.le,
    dist_zero_right,lt_div_iff₀ hk,mul_comm]

theorem round_scale {O : Set Z} (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y) :
    Round (e '' O) c ↔ RoundAt O (0:E) (1/k) := by
  let T := model c hk
  constructor
  · rintro ⟨j,hj⟩
    let u := (e.trans j.toEquiv).trans T.symm
    have hu (x : Z) : T (u x) = j (e x) := T.apply_symm_apply _
    have hi : Isometry u := by
      refine Isometry.of_dist_eq fun x y => ?_
      apply mul_left_cancel₀ hk.ne'
      rw [← model_dist (c:=c) hk,← he,hu,hu,j.isometry.dist_eq]
    refine ⟨⟨u,hi⟩, fun x => ?_⟩
    change x ∈ O ↔ (u x : E) ∈ _
    rw [← model_mem (c:=c) hk]
    change _ ↔ (T (u x) : E) ∈ _
    rw [hu,← hj, e.injective.mem_set_image]
  · rintro ⟨j,hj⟩
    let u := (e.symm.trans j.toEquiv).trans T
    have hu (x : Z) : u (e x) = T (j x) := by simp [u]
    have hi : Isometry u := by
      apply Isometry.of_dist_eq
      intro x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      rw [hu,hu,he,model_dist,j.isometry.dist_eq]
    refine ⟨⟨u,hi⟩, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    change e x ∈ e '' O ↔ (u (e x) : E) ∈ _
    rw [hu, e.injective.mem_set_image,model_mem,hj]

variable [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]

theorem scale_area (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y) (m : ℕ) (s : Set Z) :
    (μH[(m:ℝ)] (e '' s)).toReal = k^m * (μH[(m:ℝ)] s).toReal := by
  let K : ℝ≥0 := ⟨k,hk.le⟩
  have hn : K ≠ 0 := (show 0 < K from hk).ne'
  have hf : LipschitzWith K e := lipschitzWith_iff_dist_le_mul.mpr (fun x y => (he x y).le)
  have hg : AntilipschitzWith K⁻¹ e := by
    refine antilipschitzWith_iff_le_mul_dist.mpr fun x y => ?_
    rw [NNReal.coe_inv, he]
    change _ ≤ k⁻¹ * (k * dist x y)
    rw [inv_mul_cancel_left₀ hk.ne']
  have hl := hf.hausdorffMeasure_image_le (Nat.cast_nonneg m) s
  have hu := hg.le_hausdorffMeasure_image (Nat.cast_nonneg m) s
  rw [ENNReal.rpow_natCast] at hl
  rw [ENNReal.coe_inv hn,ENNReal.rpow_natCast] at hu
  have H : μH[(m:ℝ)] (e '' s) = (K : ℝ≥0∞)^m * μH[(m:ℝ)] s := by
    refine le_antisymm hl ?_
    calc
      _ ≤ (K : ℝ≥0∞)^m * ((K : ℝ≥0∞)⁻¹^m * μH[(m:ℝ)] (e '' s)) := by gcongr
      _ = _ := by
        rw [← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hn)
          ENNReal.coe_ne_top,one_pow,one_mul]
  rw [H,ENNReal.toReal_mul,ENNReal.toReal_pow]
  rfl

/-- 若 e 对应 g ↦ k²g，则 d 为把 Hausdorff 测度换成面积的同一归一化因子。 -/
theorem restore {O : Set Z} {ω A d : ℝ} {m : ℕ} (e : Z ≃ Y) (hk : 0 < k)
    (he : ∀ x y, dist (e x) (e y) = k * dist x y)
    (hA : A = d*(μH[(m:ℝ)] (e '' O)ᶜ).toReal)
    (h : A ≤ ω ∧ (A = ω ↔ Round (e '' O) c)) :
    let B := d*(μH[(m:ℝ)] Oᶜ).toReal
    k^m*B ≤ ω ∧ (k^m*B = ω ↔ RoundAt O (0:E) (1/k)) := by
  have hh : A = k^m * (d*(μH[(m:ℝ)] Oᶜ).toReal) := by
    rw [hA, ← e.image_compl, scale_area e hk he]
    ring
  dsimp only
  rw [← hh, ← round_scale (c := c) e hk he]
  exact h

end BoundaryArea.Rigidity
