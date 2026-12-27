import BoundaryArea.ParallelFrame
import BoundaryArea.TransverseExpand

/-! 速度与法向标架一起平行，因而始终构成正交单位标架。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    [FiniteDimensional ℝ E] {m : ℕ} {c v : ℝ → E} {e : Fin m → E}

theorem velocity_frame (hg : MetricAt g (c 0))
    (h : ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g c v t)
    (ho : Ortho (g (c 0)) (Fin.cons (v 0) e)) :
    ∃ F : Fin m → ℝ → E, (∀ i, F i 0 = e i) ∧ (∀ i, Parallel g c (F i)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Ortho (g (c t)) (Fin.cons (v t) (fun i => F i t)) := by
  obtain ⟨F,hF,hp,_⟩ := parallel_frame hg h (transverse_ortho ho)
  let B := fun (i : Fin (m+1)) t => (Fin.cons (v t) (fun j => F j t) : Fin (m+1) → E) i
  have hb (i : Fin (m+1)) : Parallel g c (B i) := by
    cases i using Fin.cases with
    | zero =>
      change Parallel g c v
      exact h.mono fun _ h' => ⟨h'.2.differentiableAt,h'.parallel⟩
    | succ i => simpa [B] using hp i
  have h₀ (i : Fin (m+1)) : B i 0 = (Fin.cons (v 0) e : Fin (m+1) → E) i := by
    cases i using Fin.cases <;> simp [B,hF]
  refine ⟨F,hF,hp,?_⟩
  unfold Ortho
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [parallel_metric hg h (hb i) (hb j)] with t ht
  rw [h₀,h₀,ho i j] at ht
  exact ht

omit [FiniteDimensional ℝ E] in
theorem frame_plane {X : ℝ → E} (hp : Parallel g c X)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g c v t) {u : ℝ × ℝ → E}
    (hc : ∀ t, u (0,t) = c t)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), partialD timeDir u (0,t) = v t) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun z : ℝ × ℝ => X z.2) (0,t) ∧
      nabla g u timeDir (fun z => X z.2) (0,t) = 0 := by
  filter_upwards [hp,h,hv] with t ht hg he
  refine ⟨ht.1.comp (0,t) differentiableAt_snd,?_⟩
  have hd : partialD timeDir (fun z : ℝ × ℝ => X z.2) (0,t) = deriv X t := by
    have hi : HasDerivAt (fun s : ℝ => ((0:ℝ),s)) timeDir t :=
      (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
    have hu : DifferentiableAt ℝ (fun z : ℝ × ℝ => X z.2) (0,t) :=
      ht.1.comp (0,t) differentiableAt_snd
    exact (hu.hasFDerivAt.comp_hasDerivAt _ hi).unique ht.1.hasDerivAt
  have ha := ht.2
  rw [covD_value hg.1 ht.1.hasDerivAt] at ha
  rw [nabla,hd,hc,he]
  exact ha

end BoundaryArea.LC
