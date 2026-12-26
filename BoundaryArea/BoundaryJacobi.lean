import BoundaryArea.InwardColumns

/-! 从边界点和内向单位方向构造原 Columns，并给出有限初段的比较与取等结论。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.Four
open Intrinsic LC Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]


variable {p : (𝓡∂ 4).boundary M} {w : TangentSpace (𝓡∂ 4) (p:M)}
    [IsContMDiffRiemannianBundle (𝓡∂ 4) 4 (Space 4) (fun y : M => TangentSpace (𝓡∂ 4) y)]

theorem boundary_columns4 (hu : ‖w‖ = 1) (hw : inner ℝ (height4.normal (p:M)) w < 0) :
    ∃ (d : InwardFlow p w) (ε : ℝ), 0 < ε ∧ d.path 0 = (p:M) ∧
      ∀ L ∈ Ioc 0 ε, ∃ c : Columns (𝓡∂ 4) d.path L,
        c.K = d.K ∧ EqOn c.J d.J (Icc 0 L) ∧ EqOn c.V d.V (Icc 0 L) ∧
        (∀ s ∈ Ioc 0 L, 0 < (c.J s).det) ∧
        (∀ s ∈ Ioc 0 L, follows (𝓡∂ 4) (p:M) d.Φ
          ((InwardFlow.base p,InwardFlow.vector (p:=p) w),s)) ∧
        ∀ s ∈ Icc 0 L, (ofMetric (𝓡∂ 4) M).represents (d.path s) (c.K s) := by
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4) (fun y : M => TangentSpace (𝓡∂ 4) y) :=
    IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)
  obtain ⟨d⟩ := inward_flow hu hw
  obtain ⟨ε,hε,h⟩ := d.columns
  exact ⟨d,ε,hε,d.starts,h⟩

theorem boundary_jacobi4 (hr : RicciSign (𝓡∂ 4) M)
    (hu : ‖w‖ = 1) (hw : inner ℝ (height4.normal (p:M)) w < 0) :
    ∃ (d : InwardFlow p w) (ε : ℝ), 0 < ε ∧ d.path 0 = (p:M) ∧
      ∀ L ∈ Ioc 0 ε, (0 < (d.J L).det ∧ (d.J L).det ≤ L^3) ∧
        ((d.J L).det = L^3 → ∀ s ∈ Icc 0 L, d.J s = s • (1 : Mat 3)) ∧
        ∃ c : Columns (𝓡∂ 4) d.path L, EqOn c.J d.J (Icc 0 L) ∧
          ∃ f : Frame 3 L, f.jac = c.J ∧ f.K = c.K ∧
            ∀ s ∈ Ioc 0 L, (f.shape s).trace ≤ 3 / s := by
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4) (fun y : M => TangentSpace (𝓡∂ 4) y) :=
    IsContMDiffRiemannianBundle.of_le (n:=4) (by norm_num)
  obtain ⟨d,ε,hε,h₀,h⟩ := boundary_columns4 hu hw
  refine ⟨d,ε,hε,h₀,?_⟩
  intro L hL
  obtain ⟨c,_,hj,_,hp,_,hk⟩ := h L hL
  have hn (s) (hs : s ∈ Ioc 0 L) := (hp s hs).ne'
  let f := c.variation.frame hn
  have hr' : f.RicNonneg := fun s hs => Curvature.trace hr (hk s (Ioo_subset_Icc_self hs))
  have he (s) (hs : s ∈ Icc 0 L) : f.jac s = d.J s :=
    (c.variation.original_jac hn s).trans (hj hs)
  have ht : L ∈ Icc (0:ℝ) L := ⟨hL.1.le,le_rfl⟩
  refine ⟨⟨?_,?_⟩,?_,c,hj,f,funext (c.variation.original_jac hn),rfl,?_⟩
  · rw [← hj ht]; exact hp L ⟨hL.1,le_rfl⟩
  · rw [← he L ht]; exact f.jac_comparison hr' ht
  · intro hdet s hs
    rw [← he L ht] at hdet
    rw [← he s hs]
    exact f.jac_rigid hr' hL.1 hdet hs
  · intro s hs
    simpa only [Nat.cast_ofNat] using f.laplace_comparison hr' hs

end BoundaryArea.Four
