import BoundaryArea.Capture
import BoundaryArea.Trajectories

/-! 径向重参数化把整条给定的单位速最短路嵌入逐点闭的轨道集合。 -/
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

theorem Captures.trajectory (a : Captures c f δ) {γ : ℝ → M} {l : ℝ}
    (hl : 0 < l) (h : UnitSegment γ l) (h₀ : γ 0 = (p:M)) :
    ∃ θ ∈ facing c, f.toFlow.Continues δ (l • (θ:Space 4)) (fun s => γ (s*l)) := by
  obtain ⟨θ,hθ,hγ⟩ := a.2 hl γ h h₀
  have hn : ‖l • (θ:Space 4)‖ = l := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,Angle.unit,mul_one]
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : t*l ∈ Icc 0 l :=
    ⟨mul_nonneg ht.1 hl.le,mul_le_of_le_one_left hl.le ht.2⟩
  refine ⟨θ,hθ,by simpa only [zero_mul] using h₀,?_,?_⟩
  · intro s hs t ht
    rw [h _ (hm s hs) _ (hm t ht),← sub_mul,abs_mul,abs_of_pos hl,hn]
  · intro s hs hh
    rw [hn] at hh
    rw [smul_smul]
    exact hγ _ ⟨(hm s hs).1,le_min (hm s hs).2 hh.le⟩

theorem IsPoleBall.trajectory {r : ℝ} (b : IsPoleBall c f r)
    {z : Space 4} (hz : z ∈ f.T) :
    f.toFlow.Continues δ z (fun t => f.F (t • z)) := by
  have hd : z ∈ f.toFlow.D := by rwa [b.2.1]
  refine ⟨by rw [zero_smul,f.origin],?_,?_⟩
  · exact fun _ hs _ ht => f.toFlow.straight hd hs ht
  · exact fun s hs _ => ⟨f.star _ hz s hs,rfl⟩

theorem IsPoleBall.origin_mem {r : ℝ} (b : IsPoleBall c f r) : (0:Space 4) ∈ f.T := by
  obtain ⟨z,hz,_⟩ := b.2.2.1.surjOn (mem_closedBall_self b.1.le)
  simpa only [zero_smul] using f.star z hz 0 (left_mem_Icc.mpr zero_le_one)

end BoundaryArea.Four
