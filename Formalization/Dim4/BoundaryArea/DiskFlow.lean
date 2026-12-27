import BoundaryArea.DiskBall
import BoundaryArea.Shortest

/-! 端点定义域闭且星形，其上每条径向线的距离等于初速乘以时间差。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E} {h : E →L[ℝ] ℝ}

namespace NormalDisk
variable {p : I.boundary M} {d : NormalDisk g (extChartAt I (p:M) (p:M))} {L : E ≃L[ℝ] E}
    {r : ℝ}
namespace Radius
variable (a : d.Radius L h r)
include a


omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
theorem at_end {z : E} (hz : z ∈ d.domain L r) : d.map L z ∈ (extChartAt I (p:M)).target := by
  have hm := a.target z hz (right_mem_Icc.mpr zero_le_one)
  rwa [radial,one_smul] at hm

omit [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
theorem star {z : E} (hz : z ∈ d.domain L r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • z ∈ d.domain L r := by
  refine ⟨?_,?_⟩
  · have h₀ : ‖z‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h₀
  · change d.e (L (t • z)) ∈ range I
    rw [map_smul]
    exact extChartAt_target_subset_range (I:=I) (p:M) (a.target z hz ht)

theorem rate (he : EqOn g (metricIn I (p:M)) (range I))
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    {z : E} (hz : z ∈ d.domain L r) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    dist ((extChartAt I (p:M)).symm (d.map L (u • z)))
      ((extChartAt I (p:M)).symm (d.map L (v • z))) ≤ |u-v| * ‖z‖ := by
  have hh (t : ℝ) : d.map L (t • z) = radial d.e (L z) t := by
    change d.e (L (t • z)) = _
    rw [map_smul]; rfl
  rw [hh,hh]
  have hr {s t : ℝ} (h₁ : 0 ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ 1) :=
    d.subcost he (a.ray z hz) (a.target z hz) h₁ h₂ h₃
  rcases le_total u v with hl | hl
  · have h₁ := hr hu.1 hl hv.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at h₁
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  · have h₁ := hr hv.1 hl hu.2
    rw [hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at h₁
    rwa [dist_comm,abs_of_nonneg (sub_nonneg.mpr hl)]

def flow (he : EqOn g (metricIn I (p:M)) (range I)) (hr : range I = {z | 0 ≤ h z})
    (hL : ∀ a b, g (extChartAt I (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    Flow E (p:M) where
  F := (extChartAt I (p:M)).symm ∘ d.map L
  T := d.domain L r
  closed := by
    have ha : ContinuousOn (d.map L) (closedBall 0 r) :=
      fun z hz => (a.smooth z hz).continuousAt.continuousWithinAt
    exact ha.preimage_isClosed_of_isClosed isClosed_closedBall
      (by rw [hr]; exact isClosed_le continuous_const h.continuous)
  origin := by
    rw [Function.comp_apply,d.zero]
    exact (extChartAt I (p:M)).left_inv (mem_extChartAt_source _)
  cont := (continuousOn_extChartAt_symm (p:M)).comp
    (fun z hz => (a.smooth z hz.1).continuousAt.continuousWithinAt) (fun _ hz => a.at_end hz)
  star := fun _ hz _ ht => a.star hz ht
  speed := fun _ hz _ hu _ hv => a.rate he hL hz hu hv

end Radius
end NormalDisk
end BoundaryArea.LC
