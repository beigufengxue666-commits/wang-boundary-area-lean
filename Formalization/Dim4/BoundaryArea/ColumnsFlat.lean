import BoundaryArea.ConnectionFour

/-! 在任意已构造的短射线上，由体积密度取等推出拉回度量在整段恒等。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 2 (Space 4) (fun y : M => TangentSpace I4 y)]



theorem columns_flat (hr : RicciSign I4 M) {p : (I4).boundary M} {f : Polar (Space 4) p}
    {θ : Space 4} {l : ℝ} (b : Columns I4 (fun s => f.F (s • θ)) l)
    (hp : ∀ s ∈ Ioc 0 l, 0 < (b.J s).det) (u : Space 4 → Coeff 3)
    (hm : ∀ s ∈ Icc 0 l, ∀ y z, f.G (s • θ) y z = inner ℝ y z +
        ((b.variation.A s *ᵥ u y) ⬝ᵥ (b.variation.A s *ᵥ u z) - u y ⬝ᵥ u z)) :
    (b.J l).det ≤ l^3 ∧
      ((b.J l).det = l^3 → ∀ s ∈ Icc 0 l, ∀ y z, f.G (s • θ) y z = inner ℝ y z) := by
  have hn (s) (hs : s ∈ Ioc 0 l) := (hp s hs).ne'
  let F := b.variation.frame hn
  have hc : F.RicNonneg := fun _ hs => Curvature.trace hr (b.represents hs)
  have hj : F.jac l = b.J l := b.variation.original_jac hn l
  have hl := b.length
  constructor
  · rw [← hj]
    exact F.jac_comparison hc ⟨hl.le,le_rfl⟩
  · intro h s hs y z
    have hd : F.density l = 1 := by
      rw [← hj,F.jac_det] at h
      apply mul_left_cancel₀ (pow_pos hl 3).ne'
      rw [mul_one,h]
    have ha : b.variation.A s = 1 := F.matrix_rigid hc hd hs
    rw [hm s hs,ha,one_mulVec,one_mulVec,sub_self,add_zero]

end BoundaryArea.Four
