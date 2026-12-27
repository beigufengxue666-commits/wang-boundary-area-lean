import BoundaryArea.Fan

/-! 欧氏闭球上的真实极点位于边界。零向量不能适用真子段的内部性。 -/
noncomputable section
open Metric Filter Set Topology
namespace BoundaryArea.Rigidity.Model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)

abbrev B := closedBall c 1
def O : Set (B c) := {x | (x:E) ∈ ball c 1}

open Classical in
def F (x : E) : B c :=
  if h : x ∈ closedBall c 1 then ⟨x,h⟩ else ⟨c,mem_closedBall_self zero_le_one⟩

section
omit [InnerProductSpace ℝ E]

theorem on_ball {x : E} (hx : x ∈ closedBall c 1) : (F c x : E) = x := by
  simp [F,hx]

theorem dist_F {x y : E} (hx : x ∈ closedBall c 1) (hy : y ∈ closedBall c 1) :
    dist (F c x) (F c y) = dist x y := by
  change dist (F c x : E) (F c y : E) = _
  rw [on_ball c hx,on_ball c hy]

theorem cont_F : ContinuousOn (F c) (closedBall c 1) := by
  have h : LipschitzOnWith 1 (F c) (closedBall c 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_F c hx hy]
    simp
  exact h.continuousOn

end

theorem dense_O : Dense (O c) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : (x:E) ∈ closure (ball c 1) := by
    rw [closure_ball _ one_ne_zero]
    exact x.property
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨⟨y,ball_subset_closedBall hy⟩,hy,hd⟩

theorem paths : Segments (O c) := by
  intro x hx y hy
  obtain ⟨γ,h₀,h₁,hc,hm,hd⟩ := convex_segments (convex_ball c 1) (x:E) hx (y:E) hy
  have hs : MapsTo γ (Icc 0 1) (closedBall c 1) := fun _ h => ball_subset_closedBall (hm h)
  refine ⟨(F c) ∘ γ,?_,?_,(cont_F c).comp hc hs,?_,?_⟩
  · apply Subtype.ext
    rw [Function.comp_apply,h₀,on_ball c x.property]
  · apply Subtype.ext
    rw [Function.comp_apply,h₁,on_ball c y.property]
  · intro t ht
    change (F c (γ t) : E) ∈ ball c 1
    rw [on_ball c (hs ht)]
    exact hm ht
  · intro s hs' t ht
    rw [Function.comp_apply,Function.comp_apply,dist_F c (hs hs') (hs ht),hd s hs' t ht]
    rfl

variable {c}
omit [InnerProductSpace ℝ E] in
theorem zero_on (hc : ‖c‖ = 1) : (0:E) ∈ closedBall c 1 := by
  rw [mem_closedBall,dist_zero_left,hc]

theorem inside (hc : ‖c‖ = 1) {x : E} (hx : x ∈ closedBall c 1)
    (hn : x ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t • x ∈ ball c 1 := by
  have hl : ‖x-c‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
  have h := norm_sub_sq_real x c
  have h' := norm_sub_sq_real (t • x) c
  rw [hc] at h
  rw [hc,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,real_inner_smul_left] at h'
  have hb : ‖x‖^2 ≤ 2 * inner ℝ x c := by nlinarith [norm_nonneg (x-c)]
  have hv : 0 < t * (1-t) * ‖x‖^2 :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  rw [mem_ball,dist_eq_norm]
  nlinarith only [h',hv,mul_le_mul_of_nonneg_left hb ht.1.le,sq_nonneg (‖t • x-c‖-1)]

def fan (hc : ‖c‖ = 1) : Fan E (B c) where
  p := F c 0
  c := c
  unit := hc
  D := closedBall c 1
  K := univ
  O := O c
  F := F c
  closed := isClosed_closedBall
  closedK := isClosed_univ
  op := isOpen_ball.preimage continuous_subtype_val
  dense := dense_O c
  paths := paths c
  cont := cont_F c
  radial := fun x hx => (dist_F c hx (zero_on hc)).trans (dist_zero_right x)
  before := by
    intro x hx hn u hu
    have h := inside hc hx hn hu
    change (F c (u • x) : E) ∈ ball c 1
    rwa [on_ball c (ball_subset_closedBall h)]
  pole_boundary := by
    change (F c 0 : E) ∉ ball c 1
    rw [on_ball c (zero_on hc),mem_ball,dist_zero_left,hc]
    exact lt_irrefl _
  normal := by
    refine ⟨univ,univ_mem,?_⟩
    intro x hx y hy he
    rw [← on_ball c hx.1,← on_ball c hy.1,he]

theorem complete (hc : ‖c‖ = 1) : (fan hc).CompleteRays := by
  intro θ hθ hp
  have he : dist (tip c θ) c = 1 := by
    have h := norm_sub_sq_real (tip c θ) c
    rw [tip,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*inner ℝ θ c),
      real_inner_smul_left,hθ,hc] at h
    rw [dist_eq_norm,tip]
    nlinarith only [h,norm_nonneg ((2*inner ℝ θ c) • θ-c)]
  have hm := mem_closedBall.mpr he.le
  constructor
  · change (F c (tip c θ) : E) ∉ ball c 1
    rw [on_ball c hm,mem_ball,he]
    exact lt_irrefl _
  · intro u hu
    refine ⟨?_,mem_univ _⟩
    have h := (convex_closedBall c 1).add_smul_sub_mem (zero_on hc) hm hu
    simpa only [sub_zero,zero_add] using h

theorem charts (hc : ‖c‖ = 1) : (fan hc).Charts := by
  constructor
  · intro x hx _ R hr
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : dist ((fan hc).F y) ((fan hc).F x) = dist y x :=
      dist_F c hy hx.1
    rw [he]
    exact ⟨le_mul_of_one_le_left dist_nonneg hr.le,le_mul_of_one_le_left dist_nonneg hr.le⟩
  · intro V hv hd x hx _ _
    have hm : (F c x : E) ∈ V := by rwa [on_ball c (hd hx)]
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      (show (Subtype.val : B c → E) ⁻¹' V ∈ 𝓝 (F c x) from
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hv.mem_nhds hm))
    refine ⟨⟨Subtype.val,r,hr,continuous_subtype_val.continuousOn,
      fun _ h => hs h,?_,?_⟩⟩
    · intro y _
      exact Subtype.ext (on_ball c y.property)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact on_ball c (hd hy)

/-- 运行修正后的刚性定理，确保以球面上的点为极点时所有几何字段可同时满足。 -/
theorem regression [ProperSpace E] (hc : ‖c‖ = 1) : Round (O c) c :=
  (fan hc).round (complete hc) (charts hc)

end BoundaryArea.Rigidity.Model
