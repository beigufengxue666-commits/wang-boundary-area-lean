import BoundaryArea.CriticalCover

/-! 缩短最短弦一小段，在半空间中以线段补回，识别边界距离导数与末端单位速度。 -/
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

theorem chord_estimate (he : EqOn g (metricIn I x) (range I))
    (hg : MetricAt g (extChartAt I x x)) {b d : ℝ → E} {w a : E}
    (hb : HasDerivAt b w 0) (hd : HasDerivAt d a 0)
    (hb₀ : b 0 = extChartAt I x x) (hd₀ : d 0 = extChartAt I x x)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), b t ∈ range I ∧ d t ∈ range I)
    {D : ℝ} (hp : 0 < D) (hs : g (extChartAt I x x) (a-w) (a-w) < D^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dist ((extChartAt I x).symm (b t))
      ((extChartAt I x).symm (d t)) ≤ t * D := by
  let φ := extChartAt I x
  let q := φ x
  let r := fun t : ℝ => t⁻¹ • (d t-b t)
  have hl : Tendsto r (𝓝[>] 0) (𝓝 (a-w)) := by
    simpa only [Pi.sub_apply,zero_add,hd₀,hb₀,sub_self,sub_zero] using
      (hd.sub hb).tendsto_slope_zero_right
  let f := fun z : E × E => g z.1 z.2 z.2
  have hc : ContinuousAt f (q,a-w) :=
    ((hg.smooth.continuousAt.comp (f:=fun z : E × E => z.1) (x:=(q,a-w)) continuousAt_fst).clm_apply continuousAt_snd).clm_apply
      continuousAt_snd
  obtain ⟨ε,hε,hε'⟩ := eventually_nhds_iff_ball.mp (hc.eventually (gt_mem_nhds hs))
  obtain ⟨δ,hδ,hφ⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I:=I) x)
  let A := ball q (min ε δ) ∩ range I
  have hA : Convex ℝ A := (convex_ball _ _).inter I.convex_range
  have ht : Tendsto b (𝓝[>] 0) (𝓝 q) := by
    unfold q φ; rw [← hb₀]; exact hb.continuousAt.continuousWithinAt
  have ht' : Tendsto d (𝓝[>] 0) (𝓝 q) := by
    unfold q φ; rw [← hd₀]; exact hd.continuousAt.continuousWithinAt
  have hm := ball_mem_nhds q (lt_min hε hδ)
  filter_upwards [self_mem_nhdsWithin,hr,ht.eventually (eventually_mem_set.mpr hm),
    ht'.eventually (eventually_mem_set.mpr hm),hl.eventually
      (eventually_mem_set.mpr (ball_mem_nhds _ hε))] with t ht₀ h₁ h₂ h₃ h₄
  have ht₁ : 0 < t := ht₀
  let z := fun s : ℝ => s • (d t-b t) + b t
  have hz (s) (hs : s ∈ Icc 0 1) : z s ∈ A := by
    rw [show z s = AffineMap.lineMap (b t) (d t) s from (AffineMap.lineMap_apply_module' _ _ _).symm]
    exact hA.lineMap_mem ⟨h₂,h₁.1⟩ ⟨h₃,h₁.2⟩ hs
  have h₅ : MapsTo z (Icc 0 1) φ.target := fun s h =>
    hφ ⟨ball_subset_ball (min_le_right ε δ) (hz s h).1,(hz s h).2⟩
  have h₆ : ContDiffOn ℝ 1 z (Icc 0 1) :=
    ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
  have h₇ : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I x (z s) (deriv z s) (deriv z s) ≤ (t*D)^2 := by
    intro s hs'
    have hv := hz s (Ioo_subset_Icc_self hs')
    have hdist := ball_subset_ball (min_le_left ε δ) hv.1
    have hmem : (z s,r t) ∈ ball (q,a-w) ε := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp hdist,mem_ball.mp h₄⟩
    have hbound : g (z s) (r t) (r t) < D^2 := hε' _ hmem
    have hder : deriv z s = t • r t := by
      have he' : HasDerivAt z (d t-b t) s := by
        simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (d t-b t)).add_const (b t))
      rw [he'.deriv,show t • r t = d t-b t from smul_inv_smul₀ ht₁.ne' _]
    rw [← he hv.2,hder,map_smul (g (z s)) t (r t),ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,
      smul_eq_mul,mul_pow,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hbound.le (sq_nonneg _)
  have h₈ := travel_bound (mul_pos ht₁ hp).le h₆ h₅ h₇
  simpa only [z,zero_smul,zero_add,one_smul,sub_add_cancel] using h₈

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

theorem upper_square {A B : ℝ} (ha : 0 < A)
    (hh : ∀ D : ℝ, 0 < D → B < D^2 → A ≤ D) : A^2 ≤ B := by
  by_contra! hb
  have ht : Tendsto (fun D : ℝ => D^2) (𝓝[<] A) (𝓝 (A^2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  obtain ⟨D,hD,hp,hq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((eventually_gt_nhds ha |>.filter_mono nhdsWithin_le_nhds).and (ht.eventually (lt_mem_nhds hb)))).exists
  exact (not_le.mpr (show D < A from hD)) (hh D hp hq)

theorem tangent_upper {A : E →L[ℝ] ℝ} {G : Form E} (hg : Positive G)
    {w a : E} (hw : G w w = 1)
    (hh : ∀ s D : ℝ, 0 < D → G (s • a - w) (s • a - w) < D^2 → 1 + s * A a ≤ D) :
    A a ≤ -G w a := by
  have ht : Tendsto (fun s : ℝ => 1+s*A a) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const (A a)).const_add 1
  have hh' : Tendsto (fun s : ℝ => s * (G a a - (A a)^2)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul_const (G a a - (A a)^2)
  have he : 2 * (A a + G w a) ≤ 0 := by
    apply ge_of_tendsto hh'
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds one_pos)] with s hs hp
    have h := upper_square hp (hh s)
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hw,hg.symm a w] at h
    apply le_of_mul_le_mul_left _ (show 0 < s from hs)
    nlinarith only [h]
  linarith

theorem inward_unique {G : Form E} (hg : Positive G)
    {h : E →L[ℝ] ℝ} {u v : E} (hu : G u u = 1) (hv : G v v = 1)
    (hu' : 0 < h u) (hv' : 0 < h v) (ht : ∀ a, h a = 0 → G u a = G v a) : u = v := by
  let k := h (u-v) / h (u+v)
  have hp : 0 < h (u+v) := by rw [map_add]; exact add_pos hu' hv'
  have hz : h ((u-v)-k • (u+v)) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show k = _ from (rfl : k = h (u-v) / h (u+v)),div_mul_cancel₀ _ hp.ne',sub_self]
  have ho : G (u-v) (u+v) = 0 := by
    simp only [map_sub,ContinuousLinearMap.sub_apply,map_add,hu,hv,hg.symm v u]
    ring
  have he : G (u-v) ((u-v)-k • (u+v)) = 0 := by
    rw [map_sub G,ContinuousLinearMap.sub_apply,ht _ hz,sub_self]
  rw [map_sub (G (u-v)),map_smul,ho,smul_zero,sub_zero] at he
  by_contra hne
  exact (hg.pos _ (sub_ne_zero.mpr hne)).ne' he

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

/-- 在边界距离可微的点，用缩短一段再沿图中直线补回的路径比较方向导数。 -/
theorem terminal_derivative {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I x) (range I))
    (hg : MetricAt g (extChartAt I x x))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I x x) = 0)
    {b : ℝ → E} {w : E} (hb : HasDerivAt b w 0) (hb₀ : b 0 = extChartAt I x x)
    (hw : g (extChartAt I x x) w w = 1)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), b t ∈ range I ∧
      dist p ((extChartAt I x).symm (b t)) = dist p x - t)
    {A : E →L[ℝ] ℝ} (hd : HasFDerivWithinAt
      (fun z => dist p ((extChartAt I x).symm z)) A {z | h z = 0} (extChartAt I x x)) :
    ∀ a, h a = 0 → A a = -g (extChartAt I x x) w a := by
  let φ := extChartAt I x
  let q := φ x
  have haux (a : E) (ha : h a = 0) : A a ≤ -g q w a := by
    refine tangent_upper hg.pos hw ?_
    intro s D hp hD
    let d := fun t : ℝ => t • (s • a) + q
    have h₀ : d 0 = q := by simp [d]
    have ht : HasDerivAt d (s • a) 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (s • a)).add_const q)
    have hz (t : ℝ) : h (d t) = 0 := by
      have hq : h q = 0 := hx
      simp only [d,map_add,map_smul,ha,hq,smul_zero,zero_add]
    have h₁ := chord_estimate he hg hb ht hb₀ h₀
      (hs.mono fun t ht' => ⟨ht'.1,by rw [hr]; exact (hz t).ge⟩) hp hD
    have hd' : HasFDerivWithinAt (fun z => dist p (φ.symm z)) A {z | h z = 0} (d 0) := by
      rw [h₀]; exact hd
    have h₂ := hd'.comp_hasDerivAt (f:=d) 0 ht (Eventually.of_forall hz)
    have h₃ : Tendsto (fun t : ℝ => t⁻¹ * (dist p (φ.symm (d t)) - dist p x))
        (𝓝[>] 0) (𝓝 (s * A a)) := by
      have heq : φ.symm (d 0) = x := by rw [h₀]; exact φ.left_inv (mem_extChartAt_source _)
      simpa only [Function.comp_apply,zero_add,heq,map_smul,smul_eq_mul] using
        h₂.tendsto_slope_zero_right
    apply le_of_tendsto (h₃.const_add 1)
    filter_upwards [self_mem_nhdsWithin,hs,h₁] with t ht' h₄ h₅
    have ht₀ : 0 < t := ht'
    rw [← le_sub_iff_add_le',inv_mul_le_iff₀ ht₀]
    have h₆ := dist_triangle p (φ.symm (b t)) (φ.symm (d t))
    have h₇ : dist p (φ.symm (b t)) = dist p x - t := h₄.2
    have h₈ : dist (φ.symm (b t)) (φ.symm (d t)) ≤ t * D := h₅
    linarith only [h₆,h₇,h₈]
  intro a ha
  refine le_antisymm (haux a ha) ?_
  have he' := haux (-a) (by rw [map_neg,ha,neg_zero])
  rw [map_neg,map_neg,neg_neg] at he'
  exact neg_le.mp he'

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

variable [FiniteDimensional ℝ E]

theorem NormalDisk.last_direction (d : NormalDisk g (extChartAt I x x))
    {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I x) (range I))
    (hg : ContDiffAt ℝ 3 g (extChartAt I x x))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I x x) = 0)
    (hb : Bent g h (extChartAt I x x))
    {γ : ℝ → M} {l : ℝ} (hl : 0 < l) (hu : UnitSegment γ l) (h₀ : γ 0 = x) (h₁ : γ l = p)
    (A : E →L[ℝ] ℝ) (hd : HasFDerivWithinAt
      (fun z => dist p ((extChartAt I x).symm z)) A {z | h z = 0} (extChartAt I x x)) :
    ∃ w : E, g (extChartAt I x x) w w = 1 ∧ 0 < h w ∧
      (∀ a, h a = 0 → A a = -g (extChartAt I x x) w a) ∧
      γ =ᶠ[𝓝[≥] (0:ℝ)] (extChartAt I x).symm ∘ radial d.e w := by
  obtain ⟨r,hr',ht⟩ := d.start_ray he hg hr hx hb
  let a := min l r
  have ha := lt_min hl hr'
  have hm : a ≤ l := min_le_left _ _
  obtain ⟨w,hw,hp,hw'⟩ := ht a ⟨ha,min_le_right _ _⟩ γ
    (fun s hs t ht => hu s ⟨hs.1,hs.2.trans hm⟩ t ⟨ht.1,ht.2.trans hm⟩) h₀
  let φ := extChartAt I x
  have heq (t : ℝ) (h : t ∈ Icc 0 a) : γ t = φ.symm (radial d.e w t) := by
    have hh : φ (γ t) = radial d.e w t := (hw' t h).2
    rw [← hh,φ.left_inv (hw' t h).1]
  refine ⟨w,hw,hp,?_,?_⟩
  · have hv : HasDerivAt (radial d.e w) w 0 := by
      have h₁ : DifferentiableAt ℝ d.e ((0:ℝ) • w) := by
        rw [zero_smul]; exact d.smooth.differentiableAt (by norm_num)
      have h₂ := radial_deriv h₁
      rwa [(d.begins w).2] at h₂
    have hz : radial d.e w 0 = φ x := by
      change d.e ((0:ℝ) • w) = _
      rw [zero_smul]; exact d.germ.origin
    refine terminal_derivative he d.metric hr hx hv hz hw ?_ hd
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht₀ ht₁
    have ht₂ : t ∈ Icc 0 a := ⟨le_of_lt ht₀,le_of_lt ht₁⟩
    refine ⟨?_,?_⟩
    · change d.e (t • w) ∈ range I
      rw [← (hw' t ht₂).2]
      exact mem_range_self _
    · change dist p (φ.symm (radial d.e w t)) = _
      rw [← heq t ht₂,← h₀,← h₁,hu l ⟨hl.le,le_rfl⟩ t ⟨ht₂.1,ht₂.2.trans hm⟩,
        hu l ⟨hl.le,le_rfl⟩ 0 ⟨le_rfl,hl.le⟩,sub_zero,abs_of_pos hl,
        abs_of_nonneg (sub_nonneg.mpr (ht₂.2.trans hm))]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht₀ ht₁
    exact heq t ⟨ht₀,le_of_lt ht₁⟩

end BoundaryArea.LC
end
