import BoundaryArea.MetricField

/-! 逐点检验联络唯一性所需的向量场延拓和对称差张量引理。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
open Set Filter Topology Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {x : M}

theorem extend_vector (v : TangentSpace I x) :
    ∃ Z : ∀ y : M, TangentSpace I y, SmoothFieldAt I Z x ∧ Z x = v := by
  let Z := fun y => liftAt I x y (coframe I x v)
  refine ⟨Z,?_,lift_coframe I x v⟩
  have hx : x ∈ (trivAt I x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ((trivAt I x).contMDiffAt_section_iff (IB:=I) (n:=1) (s:=Z) hx).mpr
  have hc : ContMDiffAt I 𝓘(ℝ,E) 1 (fun _ : M => coframe I x v) x := contMDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [(trivAt I x).open_baseSet.mem_nhds hx] with y hy
  have he := (trivAt I x).continuousLinearMapAt_symmL (R:=ℝ) hy (coframe I x v)
  have hy' : y ∈ (chartAt H x).source := hy
  unfold trivAt at he
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy'] at he
  exact he

theorem symmetric_skew_zero {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : α → Prop} {F : α → V} {D : α → α → V}
    (hs : ∀ i j, P i → P j → D i j = D j i)
    (hk : ∀ i j k, P i → P j → P k →
      inner ℝ (D i j) (F k) + inner ℝ (F j) (D i k) = 0)
    (hf : ∀ v, ∃ k, P k ∧ F k = v) (i j : α) (hi : P i) (hj : P j) : D i j = 0 := by
  obtain ⟨k,hk',he⟩ := hf (D i j)
  have a := hk i j k hi hj hk'
  have b := hk j k i hj hk' hi
  have c := hk k i j hk' hi hj
  rw [← real_inner_comm (F j)] at a
  rw [hs j i hj hi,← real_inner_comm (F k)] at b
  rw [hs k i hk' hi,hs k j hk' hj,← real_inner_comm (F i)] at c
  have h : inner ℝ (D i j) (F k) = 0 := by linarith
  rw [he] at h
  exact inner_self_eq_zero.mp h

end BoundaryArea.LC
