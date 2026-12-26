import BoundaryArea.GlobalFour

/-! 固定初方向后至多有一个不同于极点的最短边界端点。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance returnTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}


def Hits (F : Flow (Space 4) (p:M)) (θ : Dir) (x : (I4).boundary M) : Prop :=
  0 < dist (p:M) (x:M) ∧ dist (p:M) (x:M) • (θ:Space 4) ∈ F.D ∧
    F.F (dist (p:M) (x:M) • (θ:Space 4)) = (x:M)

namespace Hits
variable {θ : Dir} {x y : (I4).boundary M}

theorem length_le (hc : (height4.boundaryForm M).lower 1) (hx : Hits F θ x) (hy : Hits F θ y) :
    dist (p:M) (x:M) ≤ dist (p:M) (y:M) := by
  by_contra! h
  let a := dist (p:M) (y:M)
  let b := dist (p:M) (x:M)
  have ht : a/b ∈ Ioo (0:ℝ) 1 := ⟨div_pos hy.1 hx.1,(div_lt_one hx.1).mpr h⟩
  have hθ : (θ:Space 4) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have he := F.before (wall_short hc) _ hx.2.1 (smul_ne_zero hx.1.ne' hθ) _ ht
  rw [smul_smul,div_mul_cancel₀ _ hx.1.ne',hy.2.2] at he
  have hb : (y:M) ∈ ((I4).interior M)ᶜ := by
    rw [ModelWithCorners.compl_interior]
    exact y.property
  exact hb he

theorem unique (hc : (height4.boundaryForm M).lower 1) (hx : Hits F θ x) (hy : Hits F θ y) :
    x = y := by
  have he := (hx.length_le hc hy).antisymm (hy.length_le hc hx)
  have hh := hx.2.2
  rw [he,hy.2.2] at hh
  exact Subtype.ext hh.symm

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem inward (h : IsContinuation c f F) (hx : Hits F θ x) : θ ∈ facing c := by
  have hθ : (θ:Space 4) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hi := h.inward _ hx.2.1.1 (smul_ne_zero hx.1.ne' hθ)
  rw [real_inner_smul_left] at hi
  exact pos_of_mul_pos_right hi hx.1.le

end Hits

open Classical in
def exitPoint (F : Flow (Space 4) (p:M)) (θ : Dir) : (I4).boundary M :=
  if h : ∃ x, Hits F θ x then h.choose else p

theorem exit_eq (hc : (height4.boundaryForm M).lower 1) {θ : Dir} {x : (I4).boundary M}
    (hx : Hits F θ x) : exitPoint F θ = x := by
  have he : ∃ y, Hits F θ y := ⟨x,hx⟩
  rw [exitPoint,dif_pos he]
  exact he.choose_spec.unique hc hx

theorem exit_onto [CompactSpace M] (hc : (height4.boundaryForm M).lower 1)
    (h : IsContinuation c f F) :
    SurjOn (exitPoint F) (facing c) ({p}ᶜ : Set ((I4).boundary M)) := by
  intro x hx
  have hne : (p:M) ≠ (x:M) := fun he => hx (Subtype.ext he.symm)
  obtain ⟨θ,hθ,hm,he,_⟩ := h.chord hc hne
  exact ⟨θ,hθ,exit_eq hc ⟨dist_pos.mpr hne,hm,he⟩⟩

end BoundaryArea.Four
