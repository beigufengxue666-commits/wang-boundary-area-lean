import BoundaryArea.Scale

/-!
# 球给出等号的方向
不依赖于射线、光滑化、径向权函数或谱估计。允许任意维度和公共归一化因子。
-/
noncomputable section
open Set Metric MeasureTheory
namespace BoundaryArea.Rigidity

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Ω : Set Z} {k : ℝ}

theorem RoundAt.area (hk : 0 < k) (h : RoundAt Ω (0:E) (1/k))
    (m : ℕ) (q : ℝ) (c : E) :
    k^m*(q*(μH[(m:ℝ)] Ωᶜ).toReal) = q*(μH[(m:ℝ)] (sphere c 1)).toReal := by
  obtain ⟨j,hj⟩ := h
  let e := j.toEquiv.trans (model c hk)
  have he : ∀ x y, dist (e x) (e y) = k * dist x y := by
    intro x y
    change dist (model c hk (j x)) (model c hk (j y)) = _
    rw [model_dist,j.isometry.dist_eq]
  have ho : Round (e '' Ω) c := (round_scale (c:=c) e hk he).mpr ⟨j,hj⟩
  rw [← ho.hausdorff m, ← e.image_compl, scale_area e hk he]
  ring

set_option maxHeartbeats 900000 in
theorem ball_sharp (hk : 0 < k) (m : ℕ) (q : ℝ) (c : E) :
    let Ω : Set (closedBall (0:E) (1/k)) := {z | (z:E) ∈ ball (0:E) (1/k)}
    k^m*(q*(μH[(m:ℝ)] Ωᶜ).toReal) = q*(μH[(m:ℝ)] (sphere c 1)).toReal := by
  intro Ω
  have h : RoundAt Ω (0:E) (1/k) := ⟨IsometryEquiv.refl _,fun _ => Iff.rfl⟩
  exact h.area hk m q c

end BoundaryArea.Rigidity
