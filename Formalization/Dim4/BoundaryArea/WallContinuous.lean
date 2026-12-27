import BoundaryArea.WallStretch

/-! 紧贴分界面的两个半空间分别控制。 -/
noncomputable section
set_option maxHeartbeats 1900000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.Wall
variable {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E →L[ℝ] ℝ} {b : E} {x : E} {a w : ι → ℝ} {f : E → F}

theorem two_sides (ha : ∀ i, a i ≤ 0) (hb : h b = 1) (hx : h x = 0)
    {P : E → Prop} (hf : ∀ᶠ y in 𝓝[pos h] x, P y) :
    ∀ᶠ y in 𝓝 x, (y ∈ pos h → P y) ∧ (y ∈ neg h → ∀ i, P (stretch h b (a i) y)) := by
  apply (eventually_nhdsWithin_iff.mp hf).and
  rw [← eventually_nhdsWithin_iff, eventually_all]
  intro i
  have ht : Tendsto (stretch h b (a i)) (𝓝[neg h] x) (𝓝[pos h] x) := by
    simpa only [stretch_zero hx] using
      ((stretch h b (a i)).continuous.continuousWithinAt (x:=x) (s:=neg h)
        |>.tendsto_nhdsWithin (stretch_maps hb (ha i)))
  exact ht.eventually hf

omit [NormedSpace ℝ F] in
theorem join_cont (hp : x ∈ pos h → ContinuousWithinAt f (pos h) x)
    (hm : x ∈ neg h → ContinuousWithinAt f (neg h) x) : ContinuousAt f x := by
  rcases lt_trichotomy 0 (h x) with h₁|h₁|h₁
  · exact (hp h₁.le).continuousAt (h.continuous.continuousAt.eventually
      (eventually_gt_nhds h₁) |>.mono fun _ h' => h'.le)
  · rw [← continuousWithinAt_univ,← both h]
    exact (hp h₁.le).union (hm h₁.ge)
  · exact (hm h₁.le).continuousAt (h.continuous.continuousAt.eventually
      (eventually_lt_nhds h₁) |>.mono fun _ h' => h'.le)

theorem prolong_cont {n : ℕ} (hw : Moments a w n) (ha : ∀ i, a i ≤ 0)
    (hb : h b = 1) (hx : h x = 0)
    (hf : ∀ᶠ y in 𝓝[pos h] x, ContinuousWithinAt f (pos h) y) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (prolong h b a w f) y := by
  filter_upwards [two_sides ha hb hx hf] with y hy
  apply join_cont (h:=h)
  · intro hp
    exact (hy.1 hp).congr (fun _ hz => inside b a w f hz) (inside b a w f hp)
  · intro hm
    have H (i : ι) : ContinuousWithinAt (fun z => w i • f (stretch h b (a i) z)) (neg h) y :=
      ((hy.2 hm i).comp (stretch h b (a i)).continuous.continuousWithinAt
        (stretch_maps hb (ha i))).const_smul _
    have ht : ContinuousWithinAt (fun z => ∑ i, w i • f (stretch h b (a i) z)) (neg h) y :=
      tendsto_finset_sum _ (fun i _ => (H i).tendsto)
    exact ht.congr (fun _ hz => outside hw b f hz) (outside hw b f hm)

end BoundaryArea.LC.Wall
