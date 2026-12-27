import Eight.Volume

/-! 闭半空间上的紧支撑 C¹ 场可延拓为整个欧氏空间上的紧支撑 C¹ 场。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 32768
open Set Filter Topology Metric MeasureTheory
namespace BoundaryArea.Eight.Body
open LC Intrinsic Neumann Problem Wall
local notation "E" => Space 8
local notation "h₈" => height8.h
local notation "H₈" => Wall.pos height8.h

theorem inside_open {x : E} (hx : 0 < h₈ x) : H₈ ∈ 𝓝 x :=
  (height8.h.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => le_of_lt hy

theorem extend_closed {V : E → E} (hv : ContDiffOn ℝ 1 V H₈) :
    ∃ W : E → E, ContDiff ℝ 1 W ∧ EqOn W V H₈ := by
  obtain ⟨a,w,ha,hw⟩ := Wall.weights 1
  let b := EuclideanSpace.single (0:Fin 8) (1:ℝ)
  have hb : h₈ b = 1 := by
    change EuclideanSpace.single (0:Fin 8) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  let W := Wall.prolong h₈ b a w V
  have he : EqOn W V H₈ := fun _ hy => inside b a w V hy
  refine ⟨W,contDiff_iff_contDiffAt.mpr ?_,he⟩
  intro x
  rcases lt_trichotomy (h₈ x) 0 with hx|hx|hx
  · have hd (i) : ContDiffAt ℝ 1 (fun y => w i • V (stretch h₈ b (a i) y)) x := by
      have hp : 0 < h₈ (stretch h₈ b (a i) x) := by
        simpa [stretch,hb] using mul_pos_of_neg_of_neg (ha i) hx
      exact contDiffAt_const.smul ((hv.contDiffAt (inside_open hp)).comp x
        (stretch h₈ b (a i)).contDiff.contDiffAt)
    have ht : ContDiffAt ℝ 1 (fun y => ∑ i, w i • V (stretch h₈ b (a i) y)) x :=
      ContDiffAt.sum (fun i _ => hd i)
    apply ht.congr_of_eventuallyEq
    filter_upwards [height8.h.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact outside hw b V (show y ∈ neg h₈ from le_of_lt hy)
  · have hu : UniqueDiffOn ℝ H₈ := by
      rw [show H₈ = Set.range (modelWithCornersEuclideanHalfSpace 8) from height8.model.symm]
      exact (modelWithCornersEuclideanHalfSpace 8).uniqueDiffOn
    have hh : ContDiffWithinAt ℝ (↑(1:ℕ)) V H₈ x := by
      simpa only [Nat.cast_one] using hv x hx.ge
    simpa only [Nat.cast_one] using prolong_smooth hu (fun i => (ha i).le) hb hx hw hh
  exact (hv.contDiffAt (inside_open hx)).congr_of_eventuallyEq (he.eventuallyEq_of_mem (inside_open hx))

theorem extend_compact {V : E → E} (hv : ContDiffOn ℝ 1 V H₈) (hc : HasCompactSupport V) :
    ∃ W : E → E, ContDiff ℝ 1 W ∧ HasCompactSupport W ∧ EqOn W V H₈ := by
  obtain ⟨U,hU,he⟩ := extend_closed hv
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0:E)
  let b : ContDiffBump (0:E) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  refine ⟨fun y => b y • U y,b.contDiff.smul hU,b.hasCompactSupport.smul_right,?_⟩
  intro y hy
  simp only [he hy]
  by_cases hs : y ∈ tsupport V
  · have h₁ : y ∈ closedBall (0:E) b.rIn :=
      closedBall_subset_closedBall ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)) (hR hs)
    rw [b.one_of_mem_closedBall h₁,one_smul]
  rw [image_eq_zero_of_notMem_tsupport hs,smul_zero]

end BoundaryArea.Eight.Body
end
