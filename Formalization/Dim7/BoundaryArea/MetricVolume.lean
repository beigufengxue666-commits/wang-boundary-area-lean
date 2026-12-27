import BoundaryArea.Surface
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! 同一参数集的两个像。将度量微分的局部误差转化为面积误差。
参数映射不必是欧氏空间中的映射。 -/
noncomputable section
open Set MeasureTheory Function Filter Topology Metric
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X A B : Type*} [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    {s : Set X} {f : X → A} {g : X → B} {K : ℝ≥0} {m : ℕ}

theorem compare (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    μH[(m:ℝ)] (g '' s) ≤ (K:ℝ≥0∞)^m * μH[(m:ℝ)] (f '' s) := by
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  haveI : Nonempty X := ⟨x⟩
  let a := invFunOn f s
  have ha : ∀ y ∈ f '' s, a y ∈ s ∧ f (a y) = y := by
    intro y hy
    exact invFunOn_pos hy
  have hl : LipschitzOnWith K (g ∘ a) (f '' s) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    simpa only [(ha u hu).2,(ha v hv).2,comp_apply] using h _ (ha u hu).1 _ (ha v hv).1
  have hi : g '' s ⊆ (g ∘ a) '' (f '' s) := by
    rintro y ⟨z,hz,rfl⟩
    have h₁ := ha (f z) (mem_image_of_mem f hz)
    refine ⟨f z,mem_image_of_mem f hz,dist_le_zero.mp ?_⟩
    simpa only [h₁.2,dist_self,mul_zero,comp_apply] using h _ h₁.1 z hz
  have hh := hl.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  rw [ENNReal.rpow_natCast] at hh
  exact (measure_mono hi).trans hh

theorem limit {a b : ℝ≥0∞} (d : ℕ)
    (h : ∀ K : ℝ≥0, 1 < K → a ≤ (K:ℝ≥0∞)^d * b) : a ≤ b := by
  have he : Tendsto (fun K : ℝ≥0 => (K:ℝ≥0∞)^d * b) (𝓝[>] 1) (𝓝 b) := by
    have ht : Tendsto (fun K : ℝ≥0 => (K:ℝ≥0∞)^d) (𝓝[>] 1) (𝓝 1) := by
      have hh : Tendsto (fun K : ℝ≥0 => K^d) (𝓝[>] 1) (𝓝 (1:ℝ≥0)) := by
        simpa only [one_pow] using ((show Tendsto (fun x : ℝ≥0 => x) (𝓝 1) (𝓝 1) from tendsto_id).pow d).mono_left
          (nhdsWithin_le_nhds (s:=Ioi 1))
      simpa only [Function.comp_def,ENNReal.coe_pow,ENNReal.coe_one] using
        ENNReal.continuous_coe.continuousAt.tendsto.comp hh
    simpa only [Function.comp_def,one_mul] using
      (ENNReal.continuousAt_mul_const (a:=b) (b:=1) (Or.inr one_ne_zero)).tendsto.comp ht
  exact ge_of_tendsto he (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono h)

end BoundaryArea.MetricVolume
