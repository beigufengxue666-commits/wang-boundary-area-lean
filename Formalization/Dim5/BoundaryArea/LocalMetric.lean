import BoundaryArea.Completion
import BoundaryArea.Infinitesimal

/-! # 局部逆与无穷小估计的组合 -/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace Y]
    {D : Set E} {F : E → Y} {p : Y}

theorem local_metric (hc : ContinuousOn F D) (hD : Convex ℝ D)
    (hs : Segments (F '' D))
    (hu : FirstOrder D F) (hl : LowerOrder D F)
    (charts : ∀ x ∈ D, Nonempty (InverseChart D F x)) :
    Near D F ∧ Lifts D F := by
  have hf {x y : E} (hx : x ∈ D) (hy : y ∈ D) := hu.on_ball hc (convex_segments hD) hx hy
  constructor
  · intro x hx
    obtain ⟨c⟩ := charts x hx
    have ht : Tendsto F (𝓝[D] x) (𝓝 (F x)) := hc x hx
    filter_upwards [c.left, ht.eventually (eventually_mem_set.mpr (ball_mem_nhds _ c.pos)),
      self_mem_nhdsWithin] with z he hz hzD
    have hi := c.lower hl hs hx hz
    rw [he] at hi
    exact le_antisymm (hf hzD hx) hi
  · intro x hx
    obtain ⟨c⟩ := charts x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (F x) c.pos)] with y hy
    have h := hf (c.maps hy) hx
    rw [c.right _ hy] at h
    exact ⟨c.G y,c.maps hy,c.right _ hy,le_antisymm (c.lower hl hs hx hy) h⟩

end BoundaryArea.Rigidity
