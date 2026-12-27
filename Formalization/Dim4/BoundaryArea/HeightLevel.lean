import BoundaryArea.HeightShape

/-! 沿给定坐标测地线在边界点计算归一化高度的一阶与二阶导数。 -/
noncomputable section
set_option maxHeartbeats 1400000
open Manifold Set Filter Bundle Topology
open scoped Manifold ContDiff
namespace BoundaryArea.Four.Height
open Intrinsic LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (b : Height I) (p : I.boundary M)

def level (b : Height I) (p : I.boundary M) (c : ℝ → Space 4) (t : ℝ) :=
  ‖b.raw (p:M)‖⁻¹ * b.h (c t)

theorem level_nonneg (c : ℝ → Space 4) (t : ℝ) :
    0 ≤ b.level p c t ↔ c t ∈ range I := by
  have hp : 0 < ‖b.raw (p:M)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (b.raw_ne (p:M)))
  rw [level,b.model]
  exact mul_nonneg_iff_of_pos_left hp

theorem level_derivatives (c v : ℝ → Space 4) (t : ℝ)
    (u : PlaneAt p (b.normal (p:M))) (hc : c t = extChartAt I (p:M) (p:M))
    (hs : ∀ᶠ s in 𝓝 t, HasDerivAt c (v s) s)
    (hu : v t = coframe I (p:M) u)
    (hv : HasDerivAt v (-(gammaOn (metricIn I (p:M)) (range I) (c t) (v t) (v t))) t) :
    b.level p c t = 0 ∧ HasDerivAt (b.level p c) 0 t ∧
      HasDerivAt (deriv (b.level p c)) (-b.shape p u u) t := by
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (b.level p c) (‖b.raw (p:M)‖⁻¹ * b.h (v s)) s := by
    filter_upwards [hs] with s h
    exact (b.h.hasFDerivAt.comp_hasDerivAt s h).const_mul _
  refine ⟨by rw [level,hc,zero_height,mul_zero],?_,?_⟩
  · have ht := hd.self_of_nhds
    rw [hu,(b.tangent_iff p u).mp u.property,mul_zero] at ht
    exact ht
  · have ht := (b.h.hasFDerivAt.comp_hasDerivAt t hv).const_mul ‖b.raw (p:M)‖⁻¹
    rw [hc,hu,map_neg,mul_neg,← shape_eq] at ht
    exact ht.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)

end BoundaryArea.Four.Height
