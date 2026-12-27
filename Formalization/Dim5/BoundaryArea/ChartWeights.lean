import BoundaryArea.ChangeOfArea

/-! 由正交坐标中的可逆严格导数恢复正则集开性和内蕴体积权的连续性。 -/
noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

/-- 正则集外取固定值时，可逆严格导数本身已迫使正则集开。 -/
theorem open_of_charts [CompleteSpace E]
    (hd : ∃ y, ∀ x ∉ R, F x = y)
    (h : ∀ x ∈ R, Nonempty (Charts E F x (w x))) : IsOpen R := by
  obtain ⟨y,hy⟩ := hd
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  obtain ⟨d⟩ := h u hu
  let J := d.Q ∘ F ∘ d.P.symm
  have hc := d.derivative.continuousAt.comp d.hp.1
  have ha : ∀ᶠ v in 𝓝 u, J (d.P v) = d.Q y → v = u := by
    by_cases hh : J (d.P u) = d.Q y
    · let e := d.derivative.toOpenPartialHomeomorph J
      have hm : d.P u ∈ e.source := d.derivative.mem_toOpenPartialHomeomorph_source
      filter_upwards [d.P.open_source.mem_nhds d.src,
        d.hp.1.preimage_mem_nhds (e.open_source.mem_nhds hm)] with v hv hv' heq
      exact d.P.injOn hv d.src (e.injOn hv' hm (heq.trans hh.symm))
    filter_upwards [hc.eventually (eventually_ne_nhds hh)] with v hv heq
    exact (hv heq).elim
  filter_upwards [d.P.open_source.mem_nhds d.src,ha] with v hv heq
  by_contra hn
  have eq : v = u := heq (by simp only [J,comp_apply,d.P.left_inv hv,hy v hn])
  exact hn (eq.symm ▸ hu)

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Charts.small_set (d : Charts E F x a) (he : finrank ℝ E = m)
    {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ s : Set X, s ⊆ U ∧ MeasurableSet s ∧ 0 < μH[(m:ℝ)] s ∧ μH[(m:ℝ)] s < ⊤ := by
  haveI : (μH[(m:ℝ)] : Measure E).IsAddHaarMeasure := by rw [← he]; infer_instance
  obtain ⟨V,hv,h⟩ := d.hp.2 2 (by norm_num)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
    (inter_mem hv (d.hp.1.preimage_mem_nhds (ball_mem_nhds _ one_pos))))
  let s := ball x r
  have hb : Between 2 s d.P id := fun _ hy _ hz => h _ (hs hy).2.1 _ (hs hz).2.1
  have h₁ := compare (m:=m) (g:=d.P) (f:=id) (s:=s) (fun u hu v hv => (hb u hu v hv).1)
  have h₂ := compare (m:=m) (g:=id) (f:=d.P) (s:=s) (fun u hu v hv => (hb u hu v hv).2)
  rw [image_id] at h₁ h₂
  have h₃ : d.P '' s ⊆ ball (d.P x) 1 := image_subset_iff.mpr (fun _ ht => (hs ht).2.2)
  refine ⟨s,fun _ ht => (hs ht).1,measurableSet_ball,?_,?_⟩
  · obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (d.P.image_mem_nhds d.src (ball_mem_nhds x hr))
    have hpos := ((measure_ball_pos (μH[(m:ℝ)]) _ hδ).trans_le (measure_mono hδ')).trans_le h₁
    by_contra! hn
    rw [nonpos_iff_eq_zero.mp hn,mul_zero] at hpos
    exact lt_irrefl _ hpos
  · apply lt_of_le_of_lt (h₂.trans (mul_le_mul_of_nonneg_left (measure_mono h₃) (zero_le _)))
    finiteness

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

theorem Charts.local_bounds (d : Charts E F x a) (he : finrank ℝ E = m)
    (hc : ContinuousAt F x) {K : ℝ≥0} (hk : 1 < K) :
    ∃ U ∈ 𝓝 x, ∀ s : Set X, s ⊆ U → MeasurableSet s →
      let C := (K:ℝ≥0∞)^(m+m+1)
      let b := ENNReal.ofReal a * μH[(m:ℝ)] s
      μH[(m:ℝ)] (F '' s) ≤ C*b ∧ b ≤ C*μH[(m:ℝ)] (F '' s) := by
  obtain ⟨G,hg,hG⟩ := d.normalized
  obtain ⟨U,hu,h₁,h₂⟩ := coordinate_bound (G:=G) (L:=(d.L : E →L[ℝ] E)) hk d.hp d.hq hc hg hG
  refine ⟨U,hu,?_⟩
  intro s hs hms
  have hk₁ : (1:ℝ≥0∞) ≤ K := by exact_mod_cast hk.le
  have h₃ : ENNReal.ofReal a ≤ (K:ℝ≥0∞) * ENNReal.ofReal a := le_mul_of_one_le_left' hk₁
  have hr := ratio (w:=fun _ => ENNReal.ofReal a) (F:=F) (K:=K) he d.P (d.L : E →L[ℝ] E) hms
    (fun _ hy _ hz => h₁ _ (hs hy) _ (hs hz))
    (fun _ hy _ hz => h₂ _ (hs hy) _ (hs hz))
    (fun _ _ => by rw [d.jac]; exact ⟨h₃,h₃⟩)
  dsimp only at hr ⊢
  rwa [withDensity_apply _ hms,setLIntegral_const] at hr

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem cancel_volume {a b : ℝ} {K : ℝ≥0} {n : ℕ} {A B : ℝ≥0∞}
    (hb : 0 ≤ b) (hp : 0 < A) (hf : A < ⊤)
    (h₁ : ENNReal.ofReal a * A ≤ (K:ℝ≥0∞)^n * B)
    (h₂ : B ≤ (K:ℝ≥0∞)^n * (ENNReal.ofReal b * A)) :
    a ≤ (K:ℝ)^(n+n) * b := by
  have h : ENNReal.ofReal a * A ≤ ENNReal.ofReal ((K:ℝ)^(n+n) * b) * A := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal,pow_add,mul_assoc,mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le _))
  have hh := mul_le_mul_of_nonneg_right h (zero_le (A⁻¹))
  rw [mul_assoc,mul_assoc,ENNReal.mul_inv_cancel hp.ne' hf.ne,mul_one,mul_one] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

theorem chart_weights (he : finrank ℝ E = m) (ho : IsOpen R) (hc : ContinuousOn F R)
    (hp : ∀ x ∈ R, 0 < w x)
    (h : ∀ x ∈ R, Nonempty (Charts E F x (w x))) (hx : x ∈ R)
    {K : ℝ≥0} (hk : 1 < K) :
    ∀ᶠ y in 𝓝 x, let C := (K:ℝ)^((m+m+1)+(m+m+1))
                 w x ≤ C*w y ∧ w y ≤ C*w x := by
  obtain ⟨d⟩ := h x hx
  obtain ⟨U,hu,hU⟩ := d.local_bounds he (hc.continuousAt (ho.mem_nhds hx)) hk
  filter_upwards [ho.mem_nhds hx,mem_interior_iff_mem_nhds.mpr hu |>
    isOpen_interior.mem_nhds] with y hy hy'
  obtain ⟨e⟩ := h y hy
  obtain ⟨V,hv,hV⟩ := e.local_bounds he (hc.continuousAt (ho.mem_nhds hy)) hk
  obtain ⟨s,hs,hm,h₁,h₂⟩ := e.small_set he (inter_mem (mem_interior_iff_mem_nhds.mp hy') hv)
  have ha := hU s (hs.trans inter_subset_left) hm
  have hb := hV s (hs.trans inter_subset_right) hm
  exact ⟨cancel_volume (hp y hy).le h₁ h₂ ha.2 hb.1,cancel_volume (hp x hx).le h₁ h₂ hb.2 ha.1⟩

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- 局部微分均以正交坐标表示时，Jacobian 的绝对值自动连续。 -/
theorem weight_of_charts (ho : IsOpen R) (hc : ContinuousOn F R)
    (hp : ∀ x ∈ R, 0 < w x)
    (h : ∀ x ∈ R, Nonempty (Charts E F x (w x))) : ContinuousOn w R := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  let m := finrank ℝ E
  let n := (m+m+1)+(m+m+1)
  have ht (b : ℝ) : Tendsto (fun K : ℝ≥0 => (K:ℝ)^n * b) (𝓝[>] 1) (𝓝 b) := by
    have hi : Tendsto (fun K : ℝ≥0 => (K:ℝ)) (𝓝[>] 1) (𝓝 1) :=
      NNReal.continuous_coe.continuousWithinAt
    simpa only [one_pow,one_mul] using (hi.pow n).mul_const b
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨K,hK,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((ht b).eventually_lt_const hb)).exists
    filter_upwards [chart_weights (m:=m) rfl ho hc hp h hx (show 1 < K from hK)] with y hy
    exact lt_of_mul_lt_mul_left (hb'.trans_le hy.1) (by positivity)
  · intro b hb
    obtain ⟨K,hK,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((ht (w x)).eventually_lt_const hb)).exists
    filter_upwards [chart_weights (m:=m) rfl ho hc hp h hx (show 1 < K from hK)] with y hy
    exact hy.2.trans_lt hb'

end BoundaryArea.MetricVolume
end
