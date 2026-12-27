import BoundaryArea.Phase

/-!
# 终点唯一性与正则点覆盖
仅用末段的光滑距离函数构造上支撑。中间点可以依赖于该条最短线。
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace BoundaryArea.Cut
variable {E V P B Y T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace P] [T2Space P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K : ℝ≥0} {s : Set E}

/-- 点 x 固定，y 是候选最短线上靠近终点的点。
    对两端同时变化的乘积坐标，可分别在两端截取短段。 -/
theorem support_from_pieces (l r : E → Y) (z : E) (x y : Y)
    (hd : dist (l z) x + dist x y + dist y (r z) = dist (l z) (r z))
    {A : E →L[ℝ] ℝ}
    (hs : HasFDerivAt (fun w => dist (l w) x + dist x y + dist y (r w)) A z) :
    Touch (fun w => dist (l w) (r w)) z A := by
  refine ⟨_,hd,?_,hs⟩
  refine Eventually.of_forall fun w => ?_
  exact (dist_triangle (l w) y (r w)).trans
    (add_le_add (dist_triangle (l w) x y) le_rfl)

omit [NormedSpace ℝ E] in
theorem distance_lip {r l : E → Y} {L : ℝ≥0}
    (h : LipschitzOnWith K l s) (g : LipschitzOnWith L r s) :
    LipschitzOnWith (K+L) (fun z => dist (l z) (r z)) s := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [NNReal.coe_add,add_mul]
  exact (dist_dist_dist_le _ _ _ _).trans
    (add_le_add (h.dist_le_mul x hx y hy) (g.dist_le_mul x hx y hy))

structure Arrival (V P B : Type*) [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (R : Set T)
    (A : T → E →L[ℝ] ℝ) where
  v : T → V
  b : T → ℝ
  J : E → V
  phase : T → ℝ → P
  onto : Function.Surjective J
  unit : ∀ u ∈ R, ‖v u‖^2 + (b u)^2 = 1 ∧ 0 < b u
  first : ∀ u ∈ R, ∀ w, A u w = inner ℝ (v u) (J w)
  endState : ∀ u ∈ R, ∀ w ∈ R, v u = v w → b u = b w → phase u 0 = phase w 0
  cont : ∀ u ∈ R, ContinuousOn (phase u) (Icc 0 1)
  ode : ∀ u ∈ R, ∀ w ∈ R, ∀ t ∈ Icc (0:ℝ) 1,
      phase u t = phase w t → CommonODE B (phase u) (phase w) t
  start : InjOn (fun u => phase u 1) R

theorem Arrival.injective {R : Set T} {A : T → E →L[ℝ] ℝ}
    (d : Arrival V P B R A) : InjOn A R :=
  label_injective d.v d.b d.J A d.phase d.onto d.unit d.first d.endState d.cont d.ode d.start

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure]

/-- G 可取为所有单值、非临界端点图的并。hreg 只需逐点验证，
不要求事先证明割迹零测，也不要求候选标签空间有限或可数。 -/
theorem cover {ι : Type*} [Countable ι] {L : ℝ≥0}
    {l r : E → Y} (hs : IsOpen s) (hl : LipschitzOnWith K l s)
    (hr : LipschitzOnWith L r s)
    (R : E → Set T) (A : E → T → E →L[ℝ] ℝ)
    (arr : ∀ z ∈ s, Arrival V P B (R z) (A z))
    (support : ∀ z ∈ s, ∀ u ∈ R z, ∃ x y : Y,
      dist (l z) x + dist x y + dist y (r z) = dist (l z) (r z) ∧
      HasFDerivAt (fun w => dist (l w) x + dist x y + dist y (r w)) (A z u) z)
    (p : ι → Endpoint E) (G : Set E)
    (hreg : ∀ z ∈ s, (R z).Subsingleton →
      (∀ k, ∀ u ∈ (p k).D, (p k).X u = z → ((p k).dX u).det ≠ 0) → z ∈ G) :
    ∀ᵐ z ∂ν.restrict s, z ∈ G := by
  have ht : ∀ z ∈ s, ∀ u ∈ R z, Touch (fun w => dist (l w) (r w)) z (A z u) := by
    intro z hz u hu
    obtain ⟨x,y,hxy,hd⟩ := support z hz u hu
    exact support_from_pieces l r z x y hxy hd
  have hh := regular ν hs (distance_lip hl hr) R A ht (fun z hz => (arr z hz).injective) p
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [hh] with z h hz
  exact hreg z hz (h hz).1 (h hz).2

end BoundaryArea.Cut
