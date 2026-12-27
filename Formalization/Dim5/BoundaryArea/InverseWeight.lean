import BoundaryArea.ChangeOfArea
import BoundaryArea.Balance

/-! 直接使用端点图的逆面积因子，避免要求角余弦或曲率迹可测。 -/
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal
namespace BoundaryArea.MetricVolume
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Y} {w : X → ℝ} {R : Set X}
    (d : RegularMap E F w R)

include d in
theorem RegularMap.open_image {U : Set X} (ho : IsOpen U) (hs : U ⊆ R) :
    IsOpen (F '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact d.differential.maps x (hs hx) U (ho.mem_nhds hx)

variable [Nonempty X] [MeasurableSpace Y] [BorelSpace Y]

include d in
theorem RegularMap.inverse_weight :
    ∃ q : Y → ℝ, Measurable q ∧ ∀ x ∈ R, q (F x) = 2 / w x := by
  classical
  let g := invFunOn F R
  have hg (x : X) (hx : x ∈ R) : g (F x) = x := by
    obtain ⟨ha,hb⟩ := invFunOn_pos (mem_image_of_mem F hx)
    exact d.inj ha hx hb
  let q := fun y => if y ∈ F '' R then 2 / w (g y) else 0
  have hq (x : X) (hx : x ∈ R) : q (F x) = 2 / w x := by
    simp only [q,if_pos (mem_image_of_mem F hx),hg x hx]
  refine ⟨q,?_,hq⟩
  apply measurable_default (d.open_image d.op Subset.rfl) _ (y:=0)
  · intro y hy
    exact if_neg hy
  rintro _ ⟨x,hx,rfl⟩
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,hq x hx]
  apply tendsto_def.mpr
  intro V hV
  have h : ContinuousAt (fun z => 2 / w z) x :=
    continuousAt_const.div (d.cw.continuousAt (d.op.mem_nhds hx)) (d.pos x hx).ne'
  have hu := inter_mem (d.op.mem_nhds hx) (h.preimage_mem_nhds hV)
  apply mem_of_superset (d.differential.maps x hx _ hu)
  rintro _ ⟨z,hz,rfl⟩
  exact show q (F z) ∈ V by rw [hq z hz.1]; exact hz.2

end BoundaryArea.MetricVolume
