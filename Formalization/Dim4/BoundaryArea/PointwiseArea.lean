import BoundaryArea.Scan

/-! 加入换元行列式后的四维点态上界。等号迫使 t=b，且角密度取等。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle

theorem local_estimate {C : Mat 3} {d t b j w : ℝ} (hc : ConvexForm C)
    (hd : BoundaryJet C g4 t b d) (ht : 0 < t) (hb : 0 < b) (hu : b ≤ 1)
    (hw : 0 < w) (he : w*b = j) (hj : j ≤ (2*t)^3) :
    1 + d ≤ 2/w ∧ (1 + d = 2/w → t = b ∧ j = (2*t)^3) := by
  have h₀ : 0 ≤ g4 t := by unfold g4; norm_num
  have h₁ := hd.loss hc ht hb h₀
  have h₂ := mul_nonneg h₀ (sub_nonneg.mpr hc.mean)
  have h₃ : 1+d ≤ 1+D 3 (g4 t) (deriv g4 t) t b := by linarith only [h₁,h₂]
  have h₄ : t^3 * (1+d) + 1/4*(t-b)^2 ≤ b/4 := by
    have h := mul_le_mul_of_nonneg_left h₃ (pow_pos ht 3).le
    exact (add_le_add_right h _).trans (endpoint4 ht hb hu).1
  have h₅ : b/4 ≤ t^3 * (2/w) := by
    rw [← mul_div_assoc,le_div_iff₀ hw]
    rw [← he] at hj
    linarith only [hj]
  have hs := sq_nonneg (t-b)
  have h₆ : t^3 * (1+d) ≤ t^3 * (2/w) := by linarith only [h₄,h₅,hs]
  refine ⟨le_of_mul_le_mul_left h₆ (pow_pos ht 3),fun eq => ?_⟩
  rw [eq] at h₄
  have hz : (t-b)^2 = 0 := by linarith only [h₄,h₅,hs]
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz),?_⟩
  have h : b/4 = t^3 * (2/w) := by linarith only [h₄,h₅,hs]
  rw [← mul_div_assoc,eq_div_iff hw.ne'] at h
  rw [← he]
  linarith only [h]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    {ι P : Type*} [TopologicalSpace P]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem Scan.local_estimate (s : Scan P c e C b p) (hc : ∀ x, ConvexForm (C x))
    {u : Dir} (hu : (s.D u).det ≠ 0) :
    1 + s.d (s.X u) ≤ 2 / |(s.D u).det| ∧
      (1 + s.d (s.X u) = 2 / |(s.D u).det| →
        half (p,s.X u) = b (p,s.X u) ∧ s.J u = (2 * half (p,s.X u))^3) := by
  obtain ⟨w⟩ := s.measured u hu
  obtain ⟨ht,hb,hm,F,hr,hj,_⟩ := w.exit
  apply Four.local_estimate (j:=s.J u) (hc _) w.jet ht hb hm (abs_pos.mpr hu) rfl
  rw [hj,F.jac_det]
  have hl : 0 < 2*half (p,s.X u) := by positivity
  exact mul_le_of_le_one_right (pow_pos hl 3).le (F.density_le hr ⟨hl.le,le_rfl⟩)

end BoundaryArea.Four
