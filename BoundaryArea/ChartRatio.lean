import BoundaryArea.MetricVolume
import BoundaryArea.Angular

/-! 比较局部坐标中的 Hausdorff 测度。误差常数 K 来自两张坐标图及行列式连续性。
一次使用欧氏线性换元，不需要流形的体积公式。 -/
noncomputable section
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : Set X} {F : X → Y} {K : ℝ≥0} {m : ℕ} {w : X → ℝ≥0∞}

def Between {A B : Type*} [MetricSpace A] [MetricSpace B] (K : ℝ≥0) (s : Set X)
    (g : X → A) (f : X → B) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y) ∧
    dist (f x) (f y) ≤ K * dist (g x) (g y)

theorem ratio (he : finrank ℝ E = m) (P : X → E) (L : E →L[ℝ] E) (hs : MeasurableSet s)
    (h₁ : Between K s P id) (h₂ : Between K s F (L ∘ P))
    (hw : ∀ x ∈ s, ENNReal.ofReal |L.det| ≤ (K:ℝ≥0∞) * w x ∧
      w x ≤ (K:ℝ≥0∞) * ENNReal.ofReal |L.det|) :
    let C := (K : ℝ≥0∞)^(m+m+1)
    let μ := (μH[(m:ℝ)] : Measure X).withDensity w
    μH[(m:ℝ)] (F '' s) ≤ C * μ s ∧ μ s ≤ C * μH[(m:ℝ)] (F '' s) := by
  let a := ENNReal.ofReal |L.det|
  let k := (K:ℝ≥0∞)
  let A := μH[(m:ℝ)] (P '' s)
  let B := μH[(m:ℝ)] s
  let Z := μH[(m:ℝ)] (F '' s)
  let W := ∫⁻ x in s, w x ∂μH[(m:ℝ)]
  have heq : μH[(m:ℝ)] ((L ∘ P) '' s) = a * A := by
    haveI : (μH[(m:ℝ)] : Measure E).IsAddHaarMeasure := by
      rw [← he]
      infer_instance
    rw [Set.image_comp]
    exact Measure.addHaar_image_continuousLinearMap _ L _
  have hA : A ≤ k^m * B := by
    simpa only [image_id] using compare (m:=m) (f:=id) (g:=P)
      (fun x hx y hy => (h₁ x hx y hy).1)
  have hB : B ≤ k^m * A := by
    simpa only [image_id] using compare (m:=m) (g:=id) (f:=P)
      (fun x hx y hy => (h₁ x hx y hy).2)
  have hZ : Z ≤ k^m * (a*A) := by
    rw [← heq]
    exact compare fun x hx y hy => (h₂ x hx y hy).1
  have hL : a*A ≤ k^m * Z := by
    rw [← heq]
    exact compare fun x hx y hy => (h₂ x hx y hy).2
  have hl : a*B ≤ k*W := by
    have h := setLIntegral_mono' (μ:=μH[(m:ℝ)]) hs (f:=fun _ => a)
      (g:=fun x => k*w x) (fun x hx => (hw x hx).1)
    rw [setLIntegral_const,lintegral_const_mul' k _ ENNReal.coe_ne_top] at h
    exact h
  have hu : W ≤ k*a*B := by
    have h := setLIntegral_mono' (μ:=μH[(m:ℝ)]) hs (f:=w)
      (g:=fun _ => k*a) (fun x hx => (hw x hx).2)
    rwa [setLIntegral_const] at h
  dsimp only
  rw [withDensity_apply _ hs,pow_succ,pow_add]
  constructor
  · calc
      Z ≤ k^m * (a * (k^m * B)) := hZ.trans (by gcongr)
      _ = (k^m*k^m) * (a*B) := by ac_rfl
      _ ≤ (k^m*k^m) * (k*W) := by gcongr
      _ = _ := by change _ = (k^m*k^m*k)*W; ac_rfl
  · calc
      W ≤ k*a*(k^m * A) := hu.trans (by gcongr)
      _ = (k^m*k)*(a*A) := by ac_rfl
      _ ≤ (k^m*k)*(k^m*Z) := by gcongr
      _ = _ := by change _ = (k^m*k^m*k)*Z; ac_rfl

end BoundaryArea.MetricVolume
