import BoundaryArea.StartRay
import BoundaryArea.LocalPolar

/-! 一个极点、一张图、一个共同半径，同时记录所有全局最短路的初始方向。 -/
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

local instance seedTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


def Captures {p : (I4).boundary M} (c : Dir) (f : Polar (Space 4) p) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ {l : ℝ}, 0 < l → ∀ γ : ℝ → M, UnitSegment γ l → γ 0 = (p:M) →
    ∃ θ ∈ facing c, ∀ t ∈ Icc 0 (min l δ),
      t • (θ:Space 4) ∈ f.T ∧ γ t = f.F (t • (θ:Space 4))

theorem capture_of_radius {p : (I4).boundary M} {G : Space 4 → Form (Space 4)}
    {L : Space 4 ≃L[ℝ] Space 4} {r : ℝ} {c : Dir}
    {d : NormalDisk G (extChartAt I4 (p:M) (p:M))}
    (he : EqOn G (metricIn I4 (p:M)) (range I4))
    (hL : ∀ a b, G (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (ha : ∀ z, inner ℝ z (c:Space 4) = ‖height4.raw (p:M)‖⁻¹ * height4.h (L z))
    (a : d.Radius L height4.h r)

    (hd : ContDiffAt ℝ 3 G (extChartAt I4 (p:M) (p:M)))
    (hb : Bent G height4.h (extChartAt I4 (p:M) (p:M))) :
    ∃ δ, Captures c (a.polar he height4.model hL) δ := by
  obtain ⟨R,hR,h⟩ := d.start_ray he hd height4.model (height4.zero_height p) hb
  let δ := min r R
  have hδ : 0 < δ := lt_min a.pos hR
  refine ⟨δ,hδ,?_⟩
  intro l hl γ hγ h₀
  have hu : Icc 0 (min l δ) ⊆ Icc 0 l := Icc_subset_Icc_right (min_le_left _ _)
  obtain ⟨w,hw,hv,hs⟩ := h (min l δ) ⟨lt_min hl hδ,(min_le_right _ _).trans (min_le_right _ _)⟩
    γ (fun s h₁ t h₂ => hγ s (hu h₁) t (hu h₂)) h₀
  let u := L.symm w
  have heq : L u = w := L.apply_symm_apply _
  have hn : ‖u‖ = 1 := by
    have hh := hL u u
    rw [heq,hw,real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,norm_nonneg u]
  refine ⟨⟨u,mem_sphere_zero_iff_norm.mpr hn⟩,?_,?_⟩
  · change 0 < inner ℝ u (c:Space 4)
    rw [ha,heq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (height4.raw_ne _))) hv
  · intro t ht
    obtain ⟨ht',hh⟩ := hs t ht
    have he' : d.map L (t • u) = extChartAt I4 (p:M) (γ t) := by
      change d.e (L (t • u)) = _
      rw [map_smul,heq,hh]
    refine ⟨⟨?_,?_⟩,?_⟩
    · change t • u ∈ closedBall (0:Space 4) r
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hn,mul_one]
      exact ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    · change d.map L (t • u) ∈ range I4
      rw [he']; exact mem_range_self _
    · change γ t = (extChartAt I4 (p:M)).symm (d.map L (t • u))
      rw [he',PartialEquiv.left_inv _ ht']

end BoundaryArea.Four
