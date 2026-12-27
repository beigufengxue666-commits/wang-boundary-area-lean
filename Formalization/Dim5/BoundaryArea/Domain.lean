import BoundaryArea.Completion

/-!
# 最短射线覆盖的区域
D 表示仍保持最短的切向量集合，O 表示内部，F 是端点映射。
只在 D 上使用 F，允许它在定义域外任意赋值。
-/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity

variable {E Y U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] {c : E}

/-- 平直等式成立的向量集合 K 为闭集，例如可用拉回度量与原内积之差的零集。
    这里没有给定球上的平直性。 -/
structure Fan (E Y : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] where
  p : Y
  c : E
  unit : ‖c‖ = 1
  D : Set E
  K : Set E
  O : Set Y
  F : E → Y
  closed : IsClosed D
  closedK : IsClosed K
  op : IsOpen O
  dense : Dense O
  paths : Segments O
  cont : ContinuousOn F D
  radial : ∀ x ∈ D, dist (F x) p = ‖x‖
  before : ∀ x ∈ D, x ≠ 0 → ∀ u ∈ Ioo (0:ℝ) 1, F (u • x) ∈ O
  pole_boundary : p ∉ O
  normal : ∃ V ∈ 𝓝 (0:E), InjOn F (D ∩ V)

def tip (c θ : E) := (2*inner ℝ θ c) • θ

namespace Fan
variable (f : Fan E Y)

/-- 对每条内向射线，2aθ 是最短的边界终点，且沿途落在 K。 -/
def Good (θ : E) : Prop :=
  f.F (tip f.c θ) ∉ f.O ∧
  ∀ u ∈ Icc (0:ℝ) 1, u • tip f.c θ ∈ f.D ∩ f.K

def CompleteRays : Prop :=
  ∀ θ : E, ‖θ‖ = 1 → 0 < inner ℝ θ f.c → f.Good θ

theorem good_closed : IsClosed {θ | f.Good θ} := by
  have htip : Continuous (tip f.c) := by unfold tip; fun_prop
  have hend : IsClosed (f.D ∩ f.F ⁻¹' f.Oᶜ) :=
    f.cont.preimage_isClosed_of_isClosed f.closed f.op.isClosed_compl
  have he : {θ | f.Good θ} = (tip f.c ⁻¹' (f.D ∩ f.F ⁻¹' f.Oᶜ)) ∩
      ⋂ u : Icc (0:ℝ) 1, (fun θ => (u:ℝ) • tip f.c θ) ⁻¹' (f.D ∩ f.K) := by
    ext θ
    rw [mem_inter_iff,mem_iInter]
    constructor
    · intro h
      have hx := h.2 1 ⟨zero_le_one,le_rfl⟩
      rw [one_smul] at hx
      exact ⟨⟨hx.1,h.1⟩, fun u => h.2 u u.property⟩
    · intro h
      exact ⟨h.1.2,fun t ht => h.2 ⟨t,ht⟩⟩
  rw [he]
  exact (hend.preimage htip).inter (isClosed_iInter
    fun u => (f.closed.inter f.closedK).preimage (continuous_const.smul htip))

theorem decompose {x : E} (h : 0 < inner ℝ x f.c) :
    ∃ θ : E, ‖θ‖ = 1 ∧ 0 < inner ℝ θ f.c ∧ x = ‖x‖ • θ ∧
      (x ∈ ball f.c 1 ↔ ‖x‖ < 2*inner ℝ θ f.c) := by
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by intro e; simp [e] at h)
  let θ := ‖x‖⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    unfold θ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  have h₁ : inner ℝ θ f.c = ‖x‖⁻¹ * inner ℝ x f.c := real_inner_smul_left _ _ _
  refine ⟨θ,hθ,by rw [h₁]; positivity, (smul_inv_smul₀ hx.ne' x).symm, ?_⟩
  have he : ‖x‖ * inner ℝ θ f.c = inner ℝ x f.c := by
    rw [h₁,← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul]
  rw [mem_ball,dist_eq_norm]
  have hn := norm_sub_sq_real x f.c
  rw [f.unit] at hn
  constructor
  · intro hb
    apply lt_of_mul_lt_mul_left _ hx.le
    nlinarith only [hn,he,sq_lt_sq' (by linarith [norm_nonneg (x-f.c)] : -1 < ‖x-f.c‖) hb]
  · intro hh
    nlinarith only [hn,he,mul_lt_mul_of_pos_left hh hx,sq_nonneg (‖x-f.c‖-1)]

theorem inside (h : f.CompleteRays) : ball f.c 1 ⊆ f.D ∩ f.K := by
  intro x hx
  have hn : ‖x-f.c‖ < 1 := by rwa [← dist_eq_norm]
  have he := norm_sub_sq_real x f.c
  rw [f.unit] at he
  have ha : 0 < inner ℝ x f.c := by
    nlinarith only [he,sq_nonneg ‖x‖,
      sq_lt_sq' (by linarith [norm_nonneg (x-f.c)] : -1 < ‖x-f.c‖) hn]
  obtain ⟨θ,hθ,hp,hx',hi⟩ := f.decompose ha
  have hu := (h θ hθ hp).2 (‖x‖/(2*inner ℝ θ f.c))
    ⟨by positivity, ((div_lt_one (by positivity)).mpr (hi.mp hx)).le⟩
  rw [tip, smul_smul,div_mul_cancel₀ _ (by positivity),← hx'] at hu
  exact hu

theorem maps_inside (h : f.CompleteRays) : MapsTo f.F (ball f.c 1) f.O := by
  intro x hx
  have hn : ‖x-f.c‖ < 1 := by rwa [← dist_eq_norm]
  have he := norm_sub_sq_real x f.c
  rw [f.unit] at he
  have ha : 0 < inner ℝ x f.c := by
    nlinarith only [he,sq_nonneg ‖x‖,
      sq_lt_sq' (by linarith [norm_nonneg (x-f.c)] : -1 < ‖x-f.c‖) hn]
  obtain ⟨θ,hθ,hp,hx',hi⟩ := f.decompose ha
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (by intro e; simp [e] at ha)
  have hd := ((h θ hθ hp).2 1 ⟨zero_le_one,le_rfl⟩).1
  rw [one_smul] at hd
  have htip : tip f.c θ ≠ 0 := by
    apply norm_pos_iff.mp
    rw [tip,norm_smul,hθ,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*inner ℝ θ f.c)]
    positivity
  have hu := f.before _ hd htip (‖x‖/(2*inner ℝ θ f.c))
    ⟨by positivity,(div_lt_one (by positivity)).mpr (hi.mp hx)⟩
  rw [tip,smul_smul,div_mul_cancel₀ _ (by positivity),← hx'] at hu
  exact hu

theorem closed_domain (h : f.CompleteRays) : closedBall f.c 1 ⊆ f.D := by
  have hb : ball f.c 1 ⊆ f.D := fun _ hx => (f.inside h hx).1
  simpa only [closure_ball _ one_ne_zero] using closure_minimal hb f.closed

theorem maps_sphere (h : f.CompleteRays) {x : E} (hx : x ∈ sphere f.c 1) : f.F x ∉ f.O := by
  have hr : dist x f.c = 1 := hx
  by_cases hz : x = 0
  · have he : f.F x = f.p := dist_eq_zero.mp (by
      rw [f.radial x (f.closed_domain h (mem_closedBall.mpr hr.le)),hz,norm_zero])
    rw [he]
    exact f.pole_boundary
  have hn := norm_pos_iff.mpr hz
  rw [dist_eq_norm] at hr
  have hs := norm_sub_sq_real x f.c
  rw [hr,f.unit] at hs
  have ha : 0 < inner ℝ x f.c := by nlinarith only [hs,sq_pos_of_pos hn]
  obtain ⟨θ,hθ,hp,hx',_⟩ := f.decompose ha
  have he : inner ℝ x f.c = ‖x‖ * inner ℝ θ f.c := by
    conv_lhs => rw [hx',real_inner_smul_left]
  have hlen : ‖x‖ = 2*inner ℝ θ f.c := by
    apply mul_left_cancel₀ hn.ne'
    linarith only [hs,he]
  have htip : tip f.c θ = x := by rw [tip,← hlen,← hx']
  exact htip ▸ (h θ hθ hp).1

/-- 内部覆盖由紧性和局部开性推出，无需预先假定所有内部点都是径向像。 -/
theorem open_image [ProperSpace E] (h : f.CompleteRays)
    (hop : IsOpen (f.F '' ball f.c 1)) : f.F '' ball f.c 1 = f.O := by
  refine Subset.antisymm (f.maps_inside h).image_subset ?_
  let U := f.F '' ball f.c 1
  have hcl : closure U ⊆ f.F '' closedBall f.c 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn (f.cont.mono (f.closed_domain h))).isClosed
  have hb : closure U ∩ f.O ⊆ U := by
    rintro y ⟨hy,ho⟩
    obtain ⟨x,hx,rfl⟩ := hcl hy
    rcases (mem_closedBall.mp hx).lt_or_eq with he|he
    · exact mem_image_of_mem _ (mem_ball.mpr he)
    · exact (f.maps_sphere h (mem_sphere.mpr he) ho).elim
  intro y hy
  have hc : f.c ∈ ball f.c 1 := mem_ball_self zero_lt_one
  obtain ⟨γ,h₀,h₁,hγ,hm,_⟩ := f.paths _ (f.maps_inside h hc) _ hy
  have hp := isPreconnected_Icc.image γ hγ
  have hs : γ '' Icc 0 1 ⊆ U := hp.subset_of_closure_inter_subset hop
    ⟨f.F f.c,⟨0,left_mem_Icc.mpr zero_le_one,h₀⟩,mem_image_of_mem _ hc⟩
    (fun _ h' => hb ⟨h'.1,hm.image_subset h'.2⟩)
  exact hs ⟨1,right_mem_Icc.mpr zero_le_one,h₁⟩

end Fan
end BoundaryArea.Rigidity
