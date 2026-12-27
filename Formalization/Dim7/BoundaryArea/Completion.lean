import BoundaryArea.Injectivity

/-!
# 从开球上的局部等距到闭球等距
由短线段比较构造逆映射并证明两个方向的距离不增，再利用闭包延拓。
-/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] {D : Set E} {F : E → Y} {p : Y}

namespace PolarImage
variable (h : PolarImage D F p)
include h

theorem inverse : ∃ G : Y → E, (∀ x ∈ D, G (F x) = x) ∧ Near (F '' D) G := by
  classical
  let G : Y → E := fun y => if hy : y ∈ F '' D then Classical.choose hy else 0
  have he (x : E) (hx : x ∈ D) : G (F x) = x := by
    have hh : F x ∈ F '' D := ⟨x,hx,rfl⟩
    unfold G
    rw [dif_pos hh]
    exact h.injective (Classical.choose_spec hh).1 hx (Classical.choose_spec hh).2
  refine ⟨G,he,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  filter_upwards [h.lift x hx] with z hz
  obtain ⟨u,hu,rfl,hd⟩ := hz
  rw [he u hu,he x hx,hd]

theorem distance (hc : Convex ℝ D) (hs : Segments (F '' D))
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : dist (F x) (F y) = dist x y := by
  obtain ⟨G,hG,hN⟩ := h.inverse
  have hle := hN.le hs (mem_image_of_mem F hx) (mem_image_of_mem F hy)
  rw [hG x hx,hG y hy] at hle
  exact le_antisymm (h.near.le (convex_segments hc) hx hy) hle

end PolarImage

variable {c : E}

theorem completion_dist (h : PolarImage (ball c 1) F p)
    (hs : Segments (F '' ball c 1)) (hc : ContinuousOn F (closedBall c 1))
    {x y : E} (hx : x ∈ closedBall c 1) (hy : y ∈ closedBall c 1) :
    dist (F x) (F y) = dist x y := by
  let B := closedBall c 1
  have hd {a b : E} (ha : a ∈ ball c 1) (hb : b ∈ ball c 1) :=
    h.distance (convex_ball _ _) hs ha hb
  have hcont (a : E) : ContinuousOn (fun b => dist (F a) (F b)) B :=
    fun b hb => continuousWithinAt_const.dist (hc b hb)
  have hcont' (a : E) : ContinuousOn (fun b => dist a b) B :=
    (continuous_const.dist continuous_id).continuousOn
  have hstep (a : E) (h₁ : ∀ b ∈ ball c 1, dist (F a) (F b) = dist a b) :
      ∀ b ∈ B, dist (F a) (F b) = dist a b := by
    have hcl := isClosed_closedBall.isClosed_eq (hcont a) (hcont' a)
    have hsub' : ball c 1 ⊆ {b ∈ B | dist (F a) (F b) = dist a b} :=
      fun b hb => ⟨ball_subset_closedBall hb,h₁ b hb⟩
    have hsub := closure_minimal hsub' hcl
    rw [closure_ball c one_ne_zero] at hsub
    exact fun _ hb => (hsub hb).2
  apply hstep x _ y hy
  intro b hb
  rw [dist_comm,dist_comm x b]
  exact hstep b (fun _ ha => hd hb ha) x hx

theorem completion [ProperSpace E] (h : PolarImage (ball c 1) F p)
    (hs : Segments (F '' ball c 1)) (hc : ContinuousOn F (closedBall c 1))
    (hd : Dense (F '' ball c 1)) :
    Nonempty (Y ≃ᵢ closedBall c 1) := by
  let f : closedBall c 1 → Y := fun x => F x
  have hi : Isometry f := Isometry.of_dist_eq (fun x y =>
    completion_dist h hs hc x.property y.property)
  have hclosed := ((isCompact_closedBall c 1).image_of_continuousOn hc).isClosed
  have hsub := closure_minimal (image_mono (f := F) (show ball c 1 ⊆ closedBall c 1 from ball_subset_closedBall)) hclosed
  rw [hd.closure_eq] at hsub
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hf⟩ := hsub (mem_univ y)
    exact ⟨⟨x,hx⟩,hf⟩
  let e : (closedBall c 1) ≃ Y := Equiv.ofBijective f ⟨hi.injective, hsur⟩
  exact ⟨(IsometryEquiv.mk e hi).symm⟩

end BoundaryArea.Rigidity
