import BoundaryArea.Hemisphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 局部距离保持推出全局距离保持
沿最短线在参数区间上用连续归纳，不假定存在统一的局部等距半径。
-/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Set X} {v : Set Y} {F : X → Y}

/-- s 中两点可在 s 内通过参数化最短线连接，距离使用母空间的距离。 -/
def Segments (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
    ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) s ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist (c a) (c b) = |a-b| * dist x y

def Near (s : Set X) (F : X → Y) : Prop :=
  ∀ x ∈ s, ∀ᶠ z in 𝓝[s] x, dist (F z) (F x) = dist z x

theorem Near.cont (h : Near s F) : ContinuousOn F s := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun z => dist z x) (𝓝[s] x) (𝓝 0) := by
    have hc : Continuous (fun z => dist z x) := continuous_id.dist continuous_const
    simpa only [dist_self] using (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := s))
  exact ht.congr' ((h x hx).mono fun _ hz => hz.symm)

theorem Near.le (h : Near s F) (hp : Segments s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (F x) (F y) ≤ dist x y := by
  obtain ⟨c, h₀, h₁, hc, hm, hd⟩ := hp x hx y hy
  let good := {u : ℝ | dist (F (c u)) (F x) ≤ u * dist x y}
  have hcl : IsClosed (good ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (f := fun t => dist (F (c t)) (F x))
      (fun t ht => ((h.cont.comp hc hm) t ht).dist continuousWithinAt_const)
      (continuousOn_id.mul continuousOn_const)
  have hst : 0 ∈ good := by simp [good,h₀]
  have hfit : 1 ∈ good := by
    refine hcl.mem_of_ge_of_forall_exists_gt hst zero_le_one ?_
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self ht.2
    have hright : 𝓝[>] t ≤ 𝓝[Icc (0:ℝ) 1] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT ht.2.2) (fun _ hu => ⟨ht.2.1.trans hu.1.le, hu.2⟩)))
    have htend : Tendsto c (𝓝[>] t) (𝓝[s] (c t)) :=
      ((hc t ht').tendsto_nhdsWithin hm).mono_left hright
    obtain ⟨u,hu,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.2.2)).and
      (htend.eventually (h _ (hm ht')))).exists
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ht'.1.trans hu.1.le, hu.2⟩
    refine ⟨u, ?_, hu⟩
    have hstep := ht.1
    change dist (F (c t)) (F x) ≤ t * dist x y at hstep
    change dist (F (c u)) (F x) ≤ u * dist x y
    change dist (F (c u)) (F (c t)) = dist (c u) (c t) at he
    rw [hd u hu' t ht', abs_of_pos (sub_pos.mpr hu.1)] at he
    linarith only [hstep, he, dist_triangle (F (c u)) (F (c t)) (F x)]
  change dist (F (c 1)) (F x) ≤ 1 * dist x y at hfit
  rwa [h₁,dist_comm,one_mul] at hfit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_segments {D : Set E} (hc : Convex ℝ D) : Segments D := by
  intro x hx y hy
  refine ⟨fun u => x + u • (y-x), by simp, by simp,
    by fun_prop, (fun _ h => hc.add_smul_sub_mem hx hy h), ?_⟩
  intro a _ b _
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm,dist_comm y x]

end BoundaryArea.Rigidity
