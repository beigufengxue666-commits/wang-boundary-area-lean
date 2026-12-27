import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! 从黎曼距离的长度定义和紧性得到任意比例的精确分点，允许带边界。 -/
noncomputable section
open Set Manifold Bundle
open scoped Manifold ENNReal ContDiff
namespace BoundaryArea.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I

theorem approximate (x y : M) {r R : ℝ} (hr : r ∈ Icc 0 (dist x y)) (hR : dist x y < R) :
    ∃ z, dist x z = r ∧ dist x z + dist z y < R := by
  have hp := lt_of_le_of_lt dist_nonneg hR
  have h : riemannianEDist I x y < ENNReal.ofReal R := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hR
  obtain ⟨γ,h₀,h₁,hγ,hL⟩ := exists_lt_of_riemannianEDist_lt h
  have hc : ContinuousOn (fun s => dist x (γ s)) (Icc (0:ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hu : r ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by rwa [h₀,h₁,dist_self]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one hc hu
  refine ⟨γ u,he,?_⟩
  have h₁' := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc_right hu.2)) h₀ (rfl : γ u = γ u) hu.1
  have h₂' := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc_left hu.1)) (rfl : γ u = γ u) h₁ hu.2
  apply (ENNReal.ofReal_lt_ofReal_iff hp).mp
  rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
    IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I)]
  rw [← pathELength_add hu.1 hu.2] at hL
  exact lt_of_le_of_lt (add_le_add h₁' h₂') hL

theorem split [CompactSpace M] (x y : M) (r : ℝ) (hr : r ∈ Icc 0 (dist x y)) :
    ∃ z, dist x z = r ∧ dist z y = dist x y - r := by
  let S := {z | dist x z = r}
  have hS : IsCompact S :=
    (isClosed_eq (continuous_const.dist continuous_id) continuous_const).isCompact
  have hn : S.Nonempty := by
    obtain ⟨z,hz,_⟩ := approximate I x y hr (lt_add_one _)
    exact ⟨z,hz⟩
  obtain ⟨z,hz,hm⟩ := hS.exists_isMinOn hn (continuous_id.dist
    (continuous_const (y := y))).continuousOn
  change dist x z = r at hz
  refine ⟨z,hz,le_antisymm ?_ (by linarith only [dist_triangle x z y,hz])⟩
  by_contra! h
  obtain ⟨w,hw,hlt⟩ := approximate I x y hr (show dist x y < r+dist z y by linarith only [h])
  have hzw : dist z y ≤ dist w y := hm (show w ∈ S from hw)
  linarith only [hw,hlt,hzw]

end BoundaryArea.Intrinsic
