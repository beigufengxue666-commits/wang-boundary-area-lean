import BoundaryArea.IntrinsicAreaFour
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# 距离等距在边界上的光滑性

在每一点分别构造任意有限阶正规坐标，不要求各阶同时选取同一个延拓。
用相同参数的两条短射线和双边距离估计恢复初速度的欧氏 Gram 矩阵。
随后一次延拓整族向量的等距，得到正、逆坐标表达式和微分的内积恒等式。
-/
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Metric Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.SmoothRigidity
open LC Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- 闭球的标准模型。截断仅用于给出连续的全空间逆函数，在球上它就是恒等。 -/
section
variable {r : ℝ}

def clip (hr : 0 < r) (x : E) : closedBall (0:E) r :=
  ⟨(r / max r ‖x‖) • x, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have h : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left _ _)
    rw [div_mul_eq_mul_div,div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le⟩

theorem clip_eq (hr : 0 < r) {x : E} (h : x ∈ closedBall (0:E) r) :
    (clip hr x : E) = x := by
  change (r / max r ‖x‖) • x = x
  rw [max_eq_left (mem_closedBall_zero_iff.mp h), div_self hr.ne', one_smul]

def disk (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hr : 0 < r) :
    ModelWithCorners ℝ E (closedBall (0:E) r) where
  toFun := Subtype.val
  invFun := clip hr
  source := univ
  target := closedBall (0:E) r
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := Subtype.ext (clip_eq hr x.property)
  right_inv' _ hx := clip_eq hr hx
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_coe]
    exact convex_closedBall _ _
  nonempty_interior' := by
    rw [Subtype.range_coe]
    exact ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by
    have h : ∀ x : E, max r ‖x‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le hr (le_max_left _ _)).ne'
    exact ((continuous_const.div (continuous_const.max continuous_norm) h).smul
      continuous_id).subtype_mk _

end

/- 保距向量族的共同线性延拓。 -/
theorem span_pair {S : Set (E × E)}
    (h : ∀ x ∈ S, ∀ y ∈ S, inner ℝ x.1 y.1 = inner ℝ x.2 y.2)
    {u v : E × E} (hu : u ∈ Submodule.span ℝ S) (hv : v ∈ Submodule.span ℝ S) :
    inner ℝ u.1 v.1 = inner ℝ u.2 v.2 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ha,hb]
    | smul a z _ hz =>
      simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,hz]
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ha,hb]
  | smul a z _ hz =>
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,hz]

theorem rigid_family [FiniteDimensional ℝ E] {ι : Type*} (X Y : ι → E)
    (hn : ∀ i, ‖X i‖ = ‖Y i‖) (hd : ∀ i j, dist (X i) (X j) = dist (Y i) (Y j)) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ i, A (X i) = Y i := by
  let S := range (fun i => (X i,Y i))
  let T := Submodule.span ℝ S
  have h : ∀ x ∈ S, ∀ y ∈ S, inner ℝ x.1 y.1 = inner ℝ x.2 y.2 := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have a := congrArg (fun u : ℝ => u^2) (hd i j)
    simp only [dist_eq_norm,norm_sub_sq_real,hn] at a
    dsimp
    linarith only [a]
  let P := (LinearMap.fst ℝ E E).comp T.subtype
  let Q := (LinearMap.snd ℝ E E).comp T.subtype
  have he (x : T) : ‖Q x‖ = ‖P x‖ := by
    have a : inner ℝ (P x) (P x) = inner ℝ (Q x) (Q x) := span_pair h x.property x.property
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
    nlinarith only [a,norm_nonneg (P x),norm_nonneg (Q x)]
  obtain ⟨B,hB⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hb (u : LinearMap.range P) : P (B u) = (u:E) :=
    congrArg Subtype.val (DFunLike.congr_fun hB u)
  let A : LinearMap.range P →ₗᵢ[ℝ] E :=
    ⟨Q.comp B,fun u => (he (B u)).trans (congrArg norm (hb u))⟩
  refine ⟨A.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  let u : T := ⟨(X i,Y i), Submodule.subset_span (mem_range_self i)⟩
  let v := P.rangeRestrict u
  have eq : Q (B v) = Q u := by
    apply sub_eq_zero.mp
    rw [← map_sub,← norm_eq_zero,he,map_sub,hb]
    exact norm_eq_zero.mpr (sub_self (P u))
  exact (A.extend_apply v).trans eq

theorem straight_image {X : Type*} [MetricSpace X] {f : X → E} (hf : Isometry f)
    {p q a : X} {s : ℝ} (hs : 0 ≤ s)
    (ha : dist p a ≤ s * dist p q) (hb : dist a q ≤ (1-s)*dist p q) :
    f a - f p = s • (f q - f p) := by
  have h := dist_triangle p a q
  have he : dist p a = s * dist p q := by linarith only [h,ha,hb]
  have hg : dist a q = (1-s)*dist p q := by linarith only [h,ha,hb]
  apply Rigidity.unique_straight (t:=1) zero_lt_one hs
  · rw [← dist_eq_norm,← dist_eq_norm, hf.dist_eq,hf.dist_eq,dist_comm a,dist_comm q,he]
  rw [one_smul,dist_sub_right, hf.dist_eq, ← dist_eq_norm, hf.dist_eq,dist_comm q,hg]

theorem norm_slope {A B : ℝ → E} {u v : E} (ha : HasDerivAt A u 0)
    (hb : HasDerivAt B v 0) (h : A 0 = B 0) :
    Tendsto (fun t => t⁻¹*dist (A t) (B t)) (𝓝[>] (0:ℝ)) (𝓝 (dist u v)) := by
  have hd := ((ha.sub hb).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).norm
  rw [dist_eq_norm]
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add,Pi.sub_apply,h,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (show 0 < t from ht)), dist_eq_norm]

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsRiemannianManifold I M] {p : M}

theorem normal_order {g : E → Form E} {x : E} (hg : MetricAt g x)
    {n : ℕ} (hn : 2 ≤ n) (hs : ContDiffAt ℝ (n+1:ℕ) g x) :
    ∃ d : NormalDisk g x, ContDiffAt ℝ n d.e 0 ∧ ContDiffAt ℝ n d.e.symm x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨f,hf,hc,hd⟩ := hg.exponential (n:=n) (by omega) (by push_cast at hs; exact hs)
  have hd' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hd.hasFDerivAt
  have h2 : (2 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by norm_num) h2
  let e := hc.toOpenPartialHomeomorph f hd' h1
  have hi : ContDiffAt ℝ n e.symm (f 0) := hc.to_localInverse hd' h1
  rw [hf.origin] at hi
  exact ⟨⟨e,hc.mem_toOpenPartialHomeomorph_source hd' h1,hf,hc.of_le h2,hi.of_le h2,hg⟩,hc,hi⟩

theorem free_log {g : E → Form E} {x : E} (d : NormalDisk g x) :
    HasFDerivAt d.e.symm (ContinuousLinearMap.id ℝ E) x := by
  have h : HasFDerivAt d.e (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (d.e.symm x) := by
    rw [d.center]
    exact d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
  exact HasFDerivAt.of_local_left_inverse d.inverse.continuousAt h d.inverse_eq

theorem axes (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] (p : M) :
    ∃ L : E ≃L[ℝ] E, ∀ v, metricIn I p (extChartAt I p p) (L v) (L v) = ‖v‖^2 := by
  let C := coframe I p
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective C.toLinearEquiv.toLinearMap C.injective
  let A : TangentSpace I p ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
      (finCongr C.toLinearEquiv.finrank_eq)).repr.trans (stdOrthonormalBasis ℝ E).repr.symm
  refine ⟨A.symm.toContinuousLinearEquiv.trans C,fun v => ?_⟩
  change metricIn I p (extChartAt I p p) (coframe I p (A.symm v)) (coframe I p (A.symm v)) = _
  rw [metric_center,real_inner_self_eq_norm_sq,A.symm.norm_map]

def Spoke (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (f : M → E) (p q : M) (v : E) : Prop :=
  ∃ a : ℝ → M, ∃ A : ℝ → E,
    Tendsto a (𝓝[>] (0:ℝ)) (𝓝 p) ∧ A 0 = extChartAt I p p ∧ HasDerivAt A v 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), extChartAt I p (a t) = A t ∧ f (a t)-f p = t • (f q-f p)

theorem spokes {g : E → Form E} (d : NormalDisk g (extChartAt I p p))
    (he : EqOn g (metricIn I p) (range I))
    (hm : ∀ᶠ q in 𝓝 p, MapsTo (radial d.e (d.e.symm (extChartAt I p q)))
        (Icc 0 1) (extChartAt I p).target)
    {f : M → E} (hf : Isometry f) :
    ∀ᶠ q in 𝓝 p, Spoke I f p q (d.e.symm (extChartAt I p q)) := by
  have hl := d.inv_limit.comp (continuousAt_extChartAt (I:=I) p).tendsto
  have hh : ∀ᶠ v in 𝓝 (0:E), GoodRay g d.e v := d.germ.rays d.metric d.smooth
  filter_upwards [hm,d.distance_eq he,hl.eventually hh] with q hq hd hg
  let v := d.e.symm (extChartAt I p q)
  let A := radial d.e v
  let a := (extChartAt I p).symm ∘ A
  have hA : A 0 = extChartAt I p p := (d.begins v).1
  have h₀ : a 0 = p := by
    change (extChartAt I p).symm (A 0) = p
    rw [hA]
    exact (extChartAt I p).left_inv (mem_extChartAt_source p)
  have h₁ : HasDerivAt A v 0 := by
    have h₂ := d.germ.derivative d.metric (d.smooth.differentiableAt (by norm_num))
    have h₃ : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h₄ : HasFDerivAt d.e (ContinuousLinearMap.id ℝ E) ((fun t : ℝ => t • v) 0) := by
      simpa using h₂
    exact h₄.comp_hasDerivAt 0 h₃
  have h₅ : ContinuousAt a 0 :=
    (show ContinuousAt (extChartAt I p).symm (A 0) by
      rw [hA]; exact continuousAt_extChartAt_symm p).comp h₁.continuousAt
  refine ⟨a,A,?_,hA,h₁,?_⟩
  · have ht := h₅.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rwa [h₀] at ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have hu : t ∈ Icc (0:ℝ) 1 := ⟨le_of_lt ht,le_of_lt ht'⟩
  obtain ⟨hs,hw⟩ := hd v rfl hg hq
  refine ⟨(extChartAt I p).right_inv (hq hu), straight_image hf hu.1 ?_ (hw t hu)⟩
  have h : dist (a 0) (a t) ≤ (t-0)*Real.sqrt (g (extChartAt I p p) v v) :=
    d.subcost he hg hq le_rfl hu.1 hu.2
  rw [h₀,sub_zero,← hs] at h
  exact h

variable [smooth : IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]

structure StrictWall (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] where
  h : E →L[ℝ] ℝ
  axis : ∃ b, h b = 1
  model : range I = {z | 0 ≤ h z}
  on_wall : ∀ p : I.boundary M, h (extChartAt I (p:M) (p:M)) = 0
  strict : ∀ p : I.boundary M, ∀ v : E, v ≠ 0 → h v = 0 →
    0 < h (gammaOn (metricIn I (p:M)) (range I) (extChartAt I (p:M) (p:M)) v v)

variable (w : StrictWall I M)
omit [IsRiemannianManifold I M] in
include w smooth in
theorem wall_disk (p : I.boundary M) {n : ℕ} (hn : 2 ≤ n) :
    let x := extChartAt I (p:M) (p:M)
    ∃ (g : E → Form E) (d : NormalDisk g x), EqOn g (metricIn I (p:M)) (range I) ∧
      Bent g w.h x ∧ ContDiffAt ℝ n d.e 0 ∧ ContDiffAt ℝ n d.e.symm x := by
  obtain ⟨u,hu⟩ := w.axis
  have h : ContDiffWithinAt ℝ (n+1:ℕ) (metricIn I (p:M)) (range I)
      (extChartAt I (p:M) (p:M)) :=
    (metricIn_order I (k:=∞) (p:M)).of_le ENat.LEInfty.out
  obtain ⟨g,he,hd,hg⟩ := Wall.metric_extension (n:=n+1) (by omega) I.uniqueDiffOn
    w.model hu (w.on_wall p) h (positive_in I (p:M))
  obtain ⟨d,h₁,h₂⟩ := normal_order hg hn hd
  refine ⟨g,d,he,?_,h₁,h₂⟩
  intro v hv ht
  have hs := w.strict p v hv ht
  rw [gamma_extension (x:=extChartAt I (p:M) (p:M)) he I.uniqueDiffOn (mem_range_self _) hg] at hs
  exact hs

include w smooth in
theorem short_charts : ShortCharts (I.interior M) := by
  apply short_iff_strict.mpr
  intro q hq
  let p : I.boundary M := ⟨q, by rwa [← ModelWithCorners.compl_interior]⟩
  obtain ⟨g,d,he,hb,_,_⟩ := wall_disk w p (n:=2) le_rfl
  obtain ⟨U,hU,hu⟩ := d.strict_corner he w.model (w.on_wall p) hb
  exact ⟨U,hU,fun a ha b hb' _ => hu a ha b hb'⟩

include w smooth in
theorem centered (p : M) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : E → Form E) (d : NormalDisk g (extChartAt I p p)),
      EqOn g (metricIn I p) (range I) ∧ ContDiffAt ℝ n d.e 0 ∧
      ContDiffAt ℝ n d.e.symm (extChartAt I p p) ∧
      ∀ᶠ q in 𝓝 p, MapsTo (radial d.e (d.e.symm (extChartAt I p q)))
        (Icc 0 1) (extChartAt I p).target := by
  by_cases hp : p ∈ I.interior M
  · have h : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
    have hs : ContDiffAt ℝ (n+1:ℕ) (metricIn I p) (extChartAt I p p) :=
      ((metricIn_order I (k:=∞) p).contDiffAt h).of_le ENat.LEInfty.out
    haveI : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=smooth) ENat.LEInfty.out
    obtain ⟨d,h₁,h₂⟩ := normal_order (interiorMetric I hp) hn hs
    refine ⟨_,d,(fun _ _ => rfl),h₁,h₂,?_⟩
    have hl := d.inv_limit.comp (continuousAt_extChartAt (I:=I) p).tendsto
    have hm : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
      mem_interior_iff_mem_nhds.mp (openChart_mem hp).2
    exact hl.eventually (d.in_neighborhood (eventually_mem_set.mpr hm))
  let x : I.boundary M := ⟨p, by rwa [← ModelWithCorners.compl_interior]⟩
  obtain ⟨g,d,he,hb,h₁,h₂⟩ := wall_disk w x hn
  refine ⟨g,d,he,h₁,h₂,?_⟩
  filter_upwards [d.minimizing he w.model (w.on_wall x) hb] with q hq
  by_cases h : q = p
  · subst q
    intro s _
    change d.e (s • d.e.symm (extChartAt I (x:M) (x:M))) ∈ _
    rw [d.center,smul_zero,d.germ.origin]
    exact (extChartAt I p).map_source (mem_extChartAt_source p)
  exact (hq h).2.2.1

variable [CompactSpace M]

private theorem squeeze_one {x y : ℝ} (h : ∀ K : ℝ, 1 < K → x ≤ K*y) : x ≤ y := by
  have ht : Tendsto (fun K : ℝ => K*y) (𝓝[>] 1) (𝓝 (1*y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const y)
  rw [one_mul] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

include w smooth in
theorem spoke_dist {q z : M} {u v : E} {f : M → E} (hf : Isometry f)
    (L : E ≃L[ℝ] E) (hL : ∀ v, metricIn I p (extChartAt I p p) (L v) (L v) = ‖v‖^2)
    (hu : Spoke I f p q u) (hv : Spoke I f p z v) :
    dist (L.symm u) (L.symm v) = dist (f q-f p) (f z-f p) := by
  letI : IsContMDiffRiemannianBundle I 3 E (fun y : M => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n:=∞) (h:=smooth) ENat.LEInfty.out
  obtain ⟨a,A,ha,ha₀,hA,ha'⟩ := hu
  obtain ⟨b,C,hb,hb₀,hC,hb'⟩ := hv
  have hd := norm_slope (L.symm.hasFDerivAt.comp_hasDerivAt 0 hA)
    (L.symm.hasFDerivAt.comp_hasDerivAt 0 hC) (by simp only [Function.comp_apply,ha₀,hb₀])
  let D := dist (f q-f p) (f z-f p)
  let X := dist (L.symm u) (L.symm v)
  have hh : ∀ K : ℝ, 1 < K → X ≤ K*D ∧ D ≤ K*X := by
    intro K hK
    obtain ⟨U,hU,_,hbds⟩ := chart_between (short_charts w) p L hL hK
    have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * dist (L.symm (A t)) (L.symm (C t)) ≤ K*D ∧
        D ≤ K*(t⁻¹ * dist (L.symm (A t)) (L.symm (C t))) := by
      filter_upwards [ha hU,hb hU,ha',hb',self_mem_nhdsWithin] with t ht ht' ha₁ hb₁ hpos
      have ht₀ : 0 < t := hpos
      have he : dist (a t) (b t) = t * D := by
        rw [← hf.dist_eq,← dist_sub_right _ _ (f p),ha₁.2,hb₁.2,dist_eq_norm,← smul_sub,
          norm_smul,Real.norm_eq_abs,abs_of_pos ht₀]
        rw [← dist_eq_norm]
      have hs := hbds (a t) ht (b t) ht'
      rw [ha₁.1,hb₁.1,he] at hs
      constructor
      · rw [inv_mul_le_iff₀ ht₀,mul_left_comm]
        exact hs.1
      rw [mul_left_comm,le_inv_mul_iff₀ ht₀]
      exact hs.2
    exact ⟨le_of_tendsto hd (h.mono fun _ ht => ht.1),
      ge_of_tendsto (hd.const_mul K) (h.mono fun _ ht => ht.2)⟩
  exact le_antisymm (squeeze_one fun K hK => (hh K hK).1)
    (squeeze_one fun K hK => (hh K hK).2)

include w smooth in
theorem representation {f : M → E} (hf : Isometry f) (p : M) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : E → Form E) (d : NormalDisk g (extChartAt I p p)) (B : E ≃L[ℝ] E),
      ContDiffAt ℝ n d.e 0 ∧ ContDiffAt ℝ n d.e.symm (extChartAt I p p) ∧
      (∀ v : TangentSpace I p, ‖B (coframe I p v)‖^2 = ‖v‖^2) ∧
      ∀ᶠ q in 𝓝 p, f q = f p + B (d.e.symm (extChartAt I p q)) := by
  obtain ⟨g,d,he,h₁,h₂,hm⟩ := centered w p hn
  obtain ⟨L,hL⟩ := axes I p
  let V := fun q : M => d.e.symm (extChartAt I p q)
  let U := {q | Spoke I f p q (V q)}
  have hU : U ∈ 𝓝 p := spokes d he hm hf
  let X := fun q : U => L.symm (V q)
  let Y := fun q : U => f q - f p
  have hd (q z : U) : dist (X q) (X z) = dist (Y q) (Y z) :=
    spoke_dist w hf L hL q.property z.property
  have hx (q : U) : ‖X q‖ = ‖Y q‖ := by
    let o : U := ⟨p,mem_of_mem_nhds hU⟩
    have ha : X o = 0 := (congrArg L.symm d.center).trans (map_zero _)
    have hb : Y o = 0 := sub_self _
    simpa only [ha,hb,dist_zero_right] using hd q o
  obtain ⟨A,hA⟩ := rigid_family X Y hx hd
  refine ⟨g,d,L.symm.trans A.toContinuousLinearEquiv,h₁,h₂,?_,?_⟩
  · intro v
    change ‖A (L.symm (coframe I p v))‖^2 = ‖v‖^2
    rw [A.norm_map,← hL,L.apply_symm_apply,metric_center,real_inner_self_eq_norm_sq]
  filter_upwards [hU] with q hq
  change f q = f p + A (X ⟨q,hq⟩)
  rw [hA]
  exact (add_sub_cancel _ _).symm

omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
  [IsRiemannianManifold I M] [CompactSpace M] smooth in
theorem chart_germ {f : M → E} {F : E → E}
    (h : ∀ᶠ q in 𝓝 p, f q = F (extChartAt I p q)) :
    (fun y => f ((extChartAt I p).symm y)) =ᶠ[𝓝[range I] (extChartAt I p p)] F := by
  have ht : Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    have ht := (continuousAt_extChartAt_symm (I:=I) p).tendsto
    rwa [(extChartAt I p).left_inv (mem_extChartAt_source p)] at ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually h),
    extChartAt_target_mem_nhdsWithin (I:=I) p] with y hy hy'
  exact hy.trans (congrArg F ((extChartAt I p).right_inv hy'))

include w smooth in
theorem smooth_map {f : M → E} (hf : Isometry f) : ContMDiff I 𝓘(ℝ,E) ∞ f := by
  intro p
  refine contMDiffAt_iff.mpr ⟨hf.continuous.continuousAt,contDiffWithinAt_infty.mpr ?_⟩
  intro n
  obtain ⟨g,d,B,_,hd,_,h⟩ := representation w hf p (n:=n+2) (by omega)
  let F := fun y => f p + B (d.e.symm y)
  have he := chart_germ (I:=I) (F:=F) h
  have hs : ContDiffAt ℝ (n+2:ℕ) F (extChartAt I p p) :=
    contDiffAt_const.add (B.contDiff.contDiffAt.comp _ hd)
  have hn : (n : WithTop ℕ∞) ≤ (↑(n+2:ℕ)) := by exact_mod_cast Nat.le_add_right n 2
  exact (hs.of_le hn).contDiffWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin (mem_range_self _))

include w smooth in
theorem pullback {f : M → E} (hf : Isometry f) (p : M) (u v : TangentSpace I p) :
    inner ℝ (show E from mfderiv I 𝓘(ℝ,E) f p u) (show E from mfderiv I 𝓘(ℝ,E) f p v) =
      inner ℝ u v := by
  obtain ⟨g,d,B,_,_,hn,h⟩ := representation w hf p (n:=2) le_rfl
  let F := fun y => f p + B (d.e.symm y)
  have he := chart_germ (I:=I) (F:=F) h
  have hd : HasFDerivAt F (B : E →L[ℝ] E) (extChartAt I p p) :=
    (B.hasFDerivAt.comp _ (free_log d)).const_add (f p)
  have hd' : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ,E) p f)
      (B : E →L[ℝ] E) (range I) (extChartAt I p p) :=
    hd.hasFDerivWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin (mem_range_self _))
  have hD (a : TangentSpace I p) : (show E from mfderiv I 𝓘(ℝ,E) f p a) = B (coframe I p a) := by
    rw [mfderiv,if_pos ((smooth_map w hf p).mdifferentiableAt (by simp)),
      hd'.fderivWithin (I.uniqueDiffOn _ (mem_range_self _)),center_vector]
    rfl
  rw [hD u,hD v]
  have h₁ := hn (u+v)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,hn u,hn v] at h₁
  linarith only [h₁]

variable {r : ℝ} (hr : 0 < r) (e : M ≃ᵢ closedBall (0:E) r)

include w smooth in
theorem smooth_forward : ContMDiff I (disk E hr) ∞ e := by
  let f : M → E := fun x => e x
  have hf : Isometry f := isometry_subtype_coe.comp e.isometry
  intro p
  exact contMDiffAt_iff.mpr ⟨e.continuous.continuousAt,
    (contMDiffAt_iff.mp (smooth_map w hf p)).2⟩

include w smooth in
theorem smooth_backward : ContMDiff (disk E hr) I ∞ e.symm := by
  let f : M → E := fun x => e x
  have hf : Isometry f := isometry_subtype_coe.comp e.isometry
  intro z
  let p := e.symm z
  have hp : f p = (z:E) := congrArg Subtype.val (e.apply_symm_apply z)
  refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt,contDiffWithinAt_infty.mpr ?_⟩
  intro n
  obtain ⟨g,d,B,hd,_,_,h⟩ := representation w hf p (n:=n+2) (by omega)
  let G := fun y => B.symm (y - f p)
  have hG : ContDiffAt ℝ (n+2:ℕ) G (z:E) :=
    B.symm.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  have hd' : ContDiffAt ℝ (n+2:ℕ) d.e (G z) := by
    simpa only [G,hp,sub_self,map_zero] using hd
  have hF : ContDiffAt ℝ (n+2:ℕ) (d.e ∘ G) (z:E) := hd'.comp _ hG
  have hn : (n : WithTop ℕ∞) ≤ (↑(n+2:ℕ)) := by exact_mod_cast Nat.le_add_right n 2
  let a := fun y => e.symm (clip hr y)
  have ha : Tendsto a (𝓝 (z:E)) (𝓝 p) := by
    have hc : Continuous (clip (E:=E) hr) := (disk E hr).continuous_invFun
    have hz : clip hr (z:E) = z := Subtype.ext (clip_eq hr z.property)
    have ht := (show Continuous a from e.symm.continuous.comp hc).tendsto (z:E)
    rwa [show a (z:E) = p from congrArg e.symm hz] at ht
  have he : (fun y => extChartAt I p (a y)) =ᶠ[𝓝[range (disk E hr)] (z:E)] (d.e ∘ G) := by
    have he' := (continuousAt_extChartAt (I:=I) p).tendsto.eventually d.inverse_eq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ha.eventually h),
      mem_nhdsWithin_of_mem_nhds (ha.eventually he'),self_mem_nhdsWithin] with y hy hy' hy''
    have hy₁ : y ∈ closedBall (0:E) r := by
      obtain ⟨u,rfl⟩ := hy''
      exact u.property
    have hy₂ : f (a y) = y :=
      (congrArg Subtype.val (e.apply_symm_apply (clip hr y))).trans (clip_eq hr hy₁)
    have hy₃ : G y = d.e.symm (extChartAt I p (a y)) := by
      rw [hy₂] at hy
      change B.symm (y-f p) = _
      rw [sub_eq_of_eq_add' hy,B.symm_apply_apply]
    exact (hy'.symm.trans (congrArg d.e hy₃.symm))
  exact (hF.of_le hn).contDiffWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin (mem_range_self z))
end BoundaryArea.SmoothRigidity
end
