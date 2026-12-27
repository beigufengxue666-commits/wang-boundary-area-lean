import BoundaryArea.Before
import BoundaryArea.NormalCoordinates

/-! # 从以极点为起点的延拓映射恢复最短向量域
T 记录曲线仍在流形内的时刻。D 只按端点距离定义。 -/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Intrinsic
open Rigidity

variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M}

structure Flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : M) where
  F : E → M
  T : Set E
  closed : IsClosed T
  origin : F 0 = p
  cont : ContinuousOn F T
  star : ∀ x ∈ T, ∀ t ∈ Icc (0:ℝ) 1, t • x ∈ T
  speed : ∀ x ∈ T, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    dist (F (u • x)) (F (v • x)) ≤ |u-v| * ‖x‖

namespace Flow
variable (f : Flow E p)

def D := f.T ∩ {x | dist (f.F x) p = ‖x‖}

theorem closed_D : IsClosed f.D := by
  let g : E → ℝ := fun x => dist (f.F x) p - ‖x‖
  have h : ContinuousOn g f.T := 
    ((continuous_id.dist (continuous_const (y := p))).comp_continuousOn f.cont).sub
      continuous_norm.continuousOn
  have he : f.D = f.T ∩ g ⁻¹' {0} := by ext x; simp [D,g,sub_eq_zero]
  rw [he]
  exact h.preimage_isClosed_of_isClosed f.closed isClosed_singleton

theorem sublength {x : E} (hx : x ∈ f.D) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    dist (f.F (u • x)) (f.F (v • x)) = (v-u) * ‖x‖ := by
  have ha := f.speed x hx.1 0 (left_mem_Icc.mpr zero_le_one) u hu
  have hb := f.speed x hx.1 v hv 1 (right_mem_Icc.mpr zero_le_one)
  have hc := f.speed x hx.1 u hu v hv
  rw [zero_smul,f.origin,zero_sub,abs_neg,abs_of_nonneg hu.1] at ha
  rw [one_smul,abs_of_nonpos (sub_nonpos.mpr hv.2)] at hb
  rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub] at hc
  have he : dist (f.F x) p = ‖x‖ := hx.2
  rw [dist_comm] at he
  exact le_antisymm hc (by
    linarith only [he,ha,hb,dist_triangle p (f.F (u • x)) (f.F x),
      dist_triangle (f.F (u • x)) (f.F (v • x)) (f.F x)])

theorem straight {x : E} (hx : x ∈ f.D) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    dist (f.F (u • x)) (f.F (v • x)) = |u-v| * ‖x‖ := by
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact f.sublength hx hu hv h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm]
    exact f.sublength hx hv hu h

theorem star_D {x : E} (hx : x ∈ f.D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : u • x ∈ f.D := by
  have h := f.straight hx hu (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  rw [zero_smul,f.origin,sub_zero] at h
  refine ⟨f.star x hx.1 u hu,?_⟩
  change dist _ _ = ‖u • x‖
  rwa [norm_smul,Real.norm_eq_abs]

theorem before {O : Set M} (h : ShortCharts O) (x : E) (hx : x ∈ f.D) (hne : x ≠ 0)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : f.F (t • x) ∈ O := by
  apply h.before (γ := fun u => f.F (u • x)) (norm_pos_iff.mpr hne) _ _ ht
  · exact f.cont.comp (continuous_id.smul continuous_const).continuousOn (f.star x hx.1)
  · exact fun _ hu _ hv => f.straight hx hu hv

end Flow
end BoundaryArea.Intrinsic
