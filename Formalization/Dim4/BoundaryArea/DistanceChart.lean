import BoundaryArea.SphereOrthogonal

/-! 度量连续性与两点距离的局部双侧比较。最短段仅在开区间内求导。 -/
noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem norm_difference {F : Type*} [NormedAddCommGroup F] {g : E → F} {q : E} {S : Set E}
    (hg : ContinuousWithinAt g S q) (C : ℝ) :
    ContinuousWithinAt (fun y => ‖g y - g q‖ * C) S q ∧ ‖g q - g q‖ * C = 0 :=
  ⟨(hg.sub continuousWithinAt_const).norm.mul continuousWithinAt_const,by simp⟩

theorem nearby_quadratic {g : E → Form E} {q : E} {S : Set E}
    (hg : ContinuousWithinAt g S q)
    (L : E ≃L[ℝ] E) (hl : ∀ v, g q (L v) (L v) = ‖v‖^2)
    {K : ℝ} (hk : 1 < K) :
    ∀ᶠ y in 𝓝[S] q, ∀ w, g y w w ≤ (K*‖L.symm w‖)^2 ∧
      ‖L.symm w‖^2 ≤ K^2 * g y w w := by
  let a := fun y => ‖g y - g q‖ * ‖(L : E →L[ℝ] E)‖^2
  have he := norm_difference (E:=E) (F:=Form E) (g:=g) (q:=q) (S:=S) hg (‖(L : E →L[ℝ] E)‖^2)
  have ha : ContinuousWithinAt a S q := he.1
  have h₀ : a q = 0 := he.2
  have h₁ : 1 < K^2 := by nlinarith
  have hu : ∀ᶠ y in 𝓝[S] q, a y + 1 < K^2 :=
    (ha.add continuousWithinAt_const).eventually (gt_mem_nhds (by simpa [h₀] using h₁))
  have hd : ∀ᶠ y in 𝓝[S] q, 1 < K^2 * (1 - a y) :=
    (continuousWithinAt_const.mul (continuousWithinAt_const.sub ha)).eventually
      (lt_mem_nhds (by simpa [h₀] using h₁))
  filter_upwards [hu,hd] with y hy hy' w
  let v := L.symm w
  have hw : ‖w‖ ≤ ‖(L : E →L[ℝ] E)‖ * ‖v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply,v] using
      (L : E →L[ℝ] E).le_opNorm v
  have hb : |g y w w - ‖v‖^2| ≤ a y * ‖v‖^2 := by
    have he : g q w w = ‖v‖^2 := by simpa [v] using hl v
    calc
      _ = ‖(g y - g q) w w‖ := by rw [← he]; simp [Real.norm_eq_abs]
      _ ≤ ‖g y - g q‖ * ‖w‖ * ‖w‖ := (g y - g q).le_opNorm₂ w w
      _ ≤ ‖g y - g q‖ * (‖(L : E →L[ℝ] E)‖ * ‖v‖)^2 := by
        rw [mul_assoc,← sq]
        gcongr
      _ = _ := by rw [mul_pow,← mul_assoc]
  change g y w w ≤ (K*‖v‖)^2 ∧ ‖v‖^2 ≤ K^2 * g y w w
  rw [mul_pow]
  constructor
  · linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_right hy.le (sq_nonneg ‖v‖)]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sq_nonneg K),
      mul_le_mul_of_nonneg_right hy'.le (sq_nonneg ‖v‖)]

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem open_speed {z : ℝ → E} {l K : ℝ} (hl : 0 < l)
    (hc : ContinuousOn z (Icc 0 l))
    (hd : ∀ t ∈ Ioo 0 l, DifferentiableAt ℝ z t ∧ ‖deriv z t‖ ≤ K) :
    dist (z 0) (z l) ≤ K*l := by
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
    (hc 0 (left_mem_Icc.mpr hl.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hl))
  have hu : Tendsto (fun t => z (l-t)) (𝓝[>] 0) (𝓝 (z l)) := by
    apply (hc l (right_mem_Icc.mpr hl.le)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x:=l)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT hl] with t h
      exact ⟨sub_nonneg.mpr h.2.le,sub_le_self l h.1.le⟩
  have hr : Tendsto (fun t => K * ‖t - (l-t)‖) (𝓝[>] 0) (𝓝 (K*l)) := by
    have hh : Continuous (fun t => K * ‖t - (l-t)‖) := by fun_prop
    simpa [Real.norm_eq_abs,abs_of_pos hl] using
      (hh.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  refine le_of_tendsto_of_tendsto (ht.dist hu) hr ?_
  filter_upwards [Ioo_mem_nhdsGT hl] with t h
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (hd s hs).1)
    (fun s hs => (hd s hs).2) (convex_Ioo 0 l)
    ⟨sub_pos.mpr h.2,sub_lt_self l h.1⟩ h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

theorem upper_straight {A : Set E} (hA : Convex ℝ A) (ht : A ⊆ (extChartAt I p).target)
    {a b : M} (ha : a ∈ (extChartAt I p).source) (hb : b ∈ (extChartAt I p).source)
    (h₀ : extChartAt I p a ∈ A) (h₁ : extChartAt I p b ∈ A)
    (T : E →L[ℝ] E) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ y ∈ A, ∀ w, metricIn I p y w w ≤ (K * ‖T w‖)^2) :
    dist a b ≤ K * dist (T (extChartAt I p a)) (T (extChartAt I p b)) := by
  let φ := extChartAt I p
  let z := fun s : ℝ => s • (φ b - φ a) + φ a
  have hz (s) (hs : s ∈ Icc 0 1) : z s ∈ A := by
    rw [show z s = AffineMap.lineMap (φ a) (φ b) s from (AffineMap.lineMap_apply_module' _ _ _).symm]
    exact hA.lineMap_mem h₀ h₁ hs
  have h₅ : MapsTo z (Icc 0 1) φ.target := fun s h => ht (hz s h)
  have h₆ : ContDiffOn ℝ 1 z (Icc 0 1) :=
    ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
  have h₇ : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I p (z s) (deriv z s) (deriv z s) ≤
      (K * ‖T (φ b - φ a)‖)^2 := by
    intro s hs
    have hd : HasDerivAt z (φ b - φ a) s := by
      simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (φ b - φ a)).add_const (φ a))
    rw [hd.deriv]
    exact hu _ (hz s (Ioo_subset_Icc_self hs)) _
  have he := travel_bound (mul_nonneg hk (norm_nonneg _)) h₆ h₅ h₇
  rw [dist_comm (T _),dist_eq_norm (T _)]
  simpa only [z,zero_smul,zero_add,one_smul,sub_add_cancel,φ, (extChartAt I p).left_inv ha,
    (extChartAt I p).left_inv hb,map_sub] using he

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

variable [FiniteDimensional ℝ E] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem lower_segment (hs : ShortCharts (I.interior M))
    (T : E →L[ℝ] E) {K : ℝ} (hk : 0 ≤ K) {A : Set E}
    (hd : ∀ y ∈ A, ∀ w, ‖T w‖^2 ≤ K^2 * metricIn I p y w w)
    {r : ℝ} (hA : ∀ a ∈ ball p (3*r), a ∈ (extChartAt I p).source ∧ extChartAt I p a ∈ A)
    {a b : M} (ha : a ∈ ball p r) (hb : b ∈ ball p r) :
    dist (T (extChartAt I p a)) (T (extChartAt I p b)) ≤ K * dist a b := by
  by_cases hn : a = b
  · simp [hn]
  let φ := extChartAt I p
  let l := dist a b
  obtain ⟨γ,h₀,h₁,hγ,hi⟩ := unit_segment hs hn
  have hm (t) (ht : t ∈ Icc 0 l) : γ t ∈ φ.source ∧ φ (γ t) ∈ A := by
    apply hA
    have he : dist (γ t) a = t := by
      conv_lhs => rhs; rw [← h₀]
      rw [hγ t ht 0 (left_mem_Icc.mpr dist_nonneg),sub_zero,abs_of_nonneg ht.1]
    rw [mem_ball]
    have h₃ := dist_triangle (γ t) a p
    have h₄ := dist_triangle a p b
    rw [dist_comm p b] at h₄
    linarith only [mem_ball.mp ha,mem_ball.mp hb,he,h₃,h₄,show t ≤ dist a b from ht.2]
  let z := T ∘ φ ∘ γ
  have hc : ContinuousOn z (Icc 0 l) := T.continuous.comp_continuousOn
    ((continuousOn_extChartAt (I:=I) p).comp hγ.cont (fun t ht => (hm t ht).1))
  have hv (t) (ht : t ∈ Ioo 0 l) : DifferentiableAt ℝ z t ∧ ‖deriv z t‖ ≤ K := by
    obtain ⟨_,hg,hn',_⟩ := segment_geodesic hγ ht hi
    obtain ⟨hp,hq⟩ := hm t (Ioo_subset_Icc_self ht)
    have hφ := mdifferentiableAt_extChartAt (I:=I) (x:=p)
      (show γ t ∈ (chartAt H p).source by rwa [← extChartAt_source I])
    have hd' : DifferentiableAt ℝ (φ ∘ γ) t :=
      mdifferentiableAt_iff_differentiableAt.mp (hφ.comp t hg)
    have hT := T.hasFDerivAt.comp_hasDerivAt t hd'.hasDerivAt
    refine ⟨hT.differentiableAt,le_of_sq_le_sq ?_ hk⟩
    rw [show deriv z t = _ from hT.deriv]
    have h := hd _ hq (deriv (φ ∘ γ) t)
    have he := chart_velocity hg hp
    dsimp only [Function.comp_apply] at he
    rw [he,hn',mul_one] at h
    exact h
  have h := open_speed (dist_pos.mpr hn) hc hv
  simpa only [z,Function.comp_apply,h₀,h₁] using h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

variable [FiniteDimensional ℝ E] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem chart_between (hs : ShortCharts (I.interior M)) (p : M)
    (L : E ≃L[ℝ] E)
    (hl : ∀ v, metricIn I p (extChartAt I p p) (L v) (L v) = ‖v‖^2)
    {K : ℝ} (hk : 1 < K) :
    ∃ U ∈ 𝓝 p, U ⊆ (extChartAt I p).source ∧
      ∀ a ∈ U, ∀ b ∈ U,
        dist (L.symm (extChartAt I p a)) (L.symm (extChartAt I p b)) ≤ K*dist a b ∧
        dist a b ≤ K*dist (L.symm (extChartAt I p a)) (L.symm (extChartAt I p b)) := by
  haveI : IsManifold I 1 M := IsManifold.of_le (n:=3) (by norm_num)
  let φ := extChartAt I p
  have hq := nearby_quadratic (g:=metricIn I p) (metricIn_order (k:=3) I p).continuousWithinAt L hl hk
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I:=I) p) hq)
  let A := ball (φ p) ε ∩ range I
  have hA : Convex ℝ A := (convex_ball _ _).inter I.convex_range
  have hn : ∀ᶠ a in 𝓝 p, a ∈ φ.source ∧ φ a ∈ A := by
    filter_upwards [extChartAt_source_mem_nhds (I:=I) p,
      (continuousAt_extChartAt (I:=I) p).preimage_mem_nhds (ball_mem_nhds _ hε)] with a ha hb
    exact ⟨ha,hb,extChartAt_target_subset_range p (φ.map_source ha)⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let r := δ/3
  have h₁ (a) (ha : a ∈ ball p (3*r)) : a ∈ φ.source ∧ φ a ∈ A :=
    h _ (ball_subset_ball (by unfold r; linarith) ha)
  have h₂ (a) (ha : a ∈ ball p r) : a ∈ φ.source ∧ φ a ∈ A :=
    h _ (ball_subset_ball (by unfold r; linarith) ha)
  have h₃ : 0 ≤ K := zero_le_one.trans hk.le
  refine ⟨ball p r,ball_mem_nhds p (by unfold r; positivity),fun a ha => (h₂ a ha).1,?_⟩
  intro a ha b hb
  exact ⟨lower_segment hs L.symm.toContinuousLinearMap h₃
      (fun _ hy w => ((he hy).2 w).2) h₁ ha hb,
    upper_straight hA (fun _ hy => (he hy).1) (h₂ a ha).1 (h₂ b hb).1 (h₂ a ha).2 (h₂ b hb).2
      L.symm.toContinuousLinearMap h₃ (fun _ hy w => ((he hy).2 w).1)⟩

end BoundaryArea.LC
end
