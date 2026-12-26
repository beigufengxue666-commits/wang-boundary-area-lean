import BoundaryArea.GlobalFlow
import BoundaryArea.PoleTrajectory

/-! 将共同短图推广为所有最短方向上的连续端点映射。长射线的拉回度量另需构造。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

    {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {δ : ℝ}


structure IsContinuation (c : Dir) (f : Polar (Space 4) p) (F : Flow (Space 4) (p:M)) : Prop where
  shortest : F.D = F.T
  contains : f.T ⊆ F.T
  agrees : EqOn F.F f.F f.T
  near : ∀ᶠ z in 𝓝[F.T] (0:Space 4), z ∈ f.T
  inward : ∀ z ∈ F.T, z ≠ 0 → 0 < inner ℝ z (c:Space 4)
  realizes : ∀ {l : ℝ}, 0 < l → ∀ γ : ℝ → M, UnitSegment γ l → γ 0 = (p:M) →
    ∃ θ ∈ facing c, l • (θ:Space 4) ∈ F.T ∧
      ∀ t ∈ Icc 0 l, F.F (t • (θ:Space 4)) = γ t

variable [CompactSpace M]

theorem continuation {r : ℝ} (h : IsPoleBall c f r) (a : Captures c f δ)
    (hs : f.toFlow.Single δ) : IsContinuation c f (hs.globalFlow h.origin_mem) := by
  have hδ := a.1
  refine ⟨hs.all_shortest h.origin_mem,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact f.toFlow.mem_vectors.mpr ⟨_,h.trajectory hz⟩
  · intro z hz
    have hh := (h.trajectory hz).endpoint hs
    rw [one_smul] at hh
    exact hh
  · change ∀ᶠ z in 𝓝[f.toFlow.vectors δ] (0:Space 4), z ∈ f.T
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:Space 4) hδ)]
      with z hz hn
    obtain ⟨γ,hγ⟩ := f.toFlow.mem_vectors.mp hz
    rw [mem_ball,dist_zero_right] at hn
    simpa only [one_smul] using (hγ.germ 1 (right_mem_Icc.mpr zero_le_one) (by rwa [one_mul])).1
  · intro z hz hne
    obtain ⟨γ,hγ⟩ := f.toFlow.mem_vectors.mp hz
    have hn := norm_pos_iff.mpr hne
    obtain ⟨t,ht,hlt⟩ := exists_between (lt_min zero_lt_one (div_pos hδ hn))
    have hu := (hγ.germ t ⟨ht.le,hlt.le.trans (min_le_left _ _)⟩
      ((lt_div_iff₀ hn).mp (hlt.trans_le (min_le_right _ _)))).1
    have hw := h.2.2.2.1 _ hu (smul_ne_zero ht.ne' hne)
    rw [real_inner_smul_left] at hw
    exact pos_of_mul_pos_right hw ht.le
  · intro l hl γ hγ h₀
    obtain ⟨θ,hθ,hc⟩ := a.trajectory hl hγ h₀
    refine ⟨θ,hθ,f.toFlow.mem_vectors.mpr ⟨_,hc⟩,?_⟩
    intro t ht
    have ht' : t/l ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩
    have hh := hc.along hs ht'
    rw [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh
    exact hh

end BoundaryArea.Four
