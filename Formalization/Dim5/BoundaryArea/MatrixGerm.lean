import BoundaryArea.JetExtend
import BoundaryArea.Variation

/-! 同时延拓全部矩阵元。只有有限多个指标，故可在同一个闭区间保留原方程。 -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Matrix Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {m : ℕ}

theorem matrix_germ {J V K : ℝ → Mat m}
    (h₀ : J 0 = 0) (h₁ : V 0 = 1)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), MD J (V s) s ∧ MD V (-(K s * J s)) s ∧ (K s)ᵀ = K s)
    (hk : ∀ i j, ContDiffAt ℝ 1 (fun t => K t i j) 0)
    (hw : ∀ i j, ContDiffAt ℝ 1 (fun t => (-(K t * J t)) i j) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ Ioc 0 ε, ∃ r : Variation m L,
      r.K = K ∧ EqOn r.J J (Icc 0 L) ∧ EqOn r.V V (Icc 0 L) := by
  choose a b c d p using fun i j => extend_three (J:=fun s => J s i j)
    (V:=fun s => V s i j) (hw i j)
    (h.mono fun _ hs => hs.1 i j) (h.mono fun _ hs => hs.2.1 i j)
  let A : ℝ → Mat m := fun s i j => a i j s
  let B : ℝ → Mat m := fun s i j => b i j s
  let C : ℝ → Mat m := fun s i j => c i j s
  let D : ℝ → Mat m := fun s i j => d i j s
  have he : ∀ᶠ s in 𝓝 (0:ℝ), A s = J s ∧ B s = V s ∧ C s = -(K s * J s) ∧
      (K s)ᵀ = K s ∧ ∀ i j, ContinuousAt (fun t => K t i j) s := by
    have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      let f := (p i j).2.2.2.2
      f.1.and (f.2.1.and f.2.2)
    have k := eventually_all.mpr fun i => eventually_all.mpr fun j => (hk i j).eventually (by simp)
    filter_upwards [e,h,k] with s hs hh kk
    exact ⟨Matrix.ext fun i j => (hs i j).1,Matrix.ext fun i j => (hs i j).2.1,
      Matrix.ext fun i j => (hs i j).2.2,hh.2.2,fun i j => (kk i j).continuousAt⟩
  obtain ⟨r,hr,hh⟩ := eventually_nhds_iff_ball.mp he
  refine ⟨r/2,half_pos hr,?_⟩
  intro L hL
  have w (s) (hs : s ∈ Icc 0 L) : s ∈ ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans hL.2) (half_lt_self hr)
  refine ⟨⟨A,B,C,D,K,fun t i j => (p i j).1 t,fun t i j => (p i j).2.1 t,
    fun t i j => (p i j).2.2.1 t,fun i j => (p i j).2.2.2.1,
    fun i j t ht => ((hh t (w t ht)).2.2.2.2 i j).continuousWithinAt,
    he.self_of_nhds.1.trans h₀,he.self_of_nhds.2.1.trans h₁,?_,
    fun s hs => (hh s (w s hs)).2.2.2.1⟩,rfl,fun s hs => (hh s (w s hs)).1,
    fun s hs => (hh s (w s hs)).2.1⟩
  intro s hs
  rw [(hh s (w s hs)).1]
  exact (hh s (w s hs)).2.2.1

end BoundaryArea.LC
