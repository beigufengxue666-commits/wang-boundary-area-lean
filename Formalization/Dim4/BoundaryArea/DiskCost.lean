import BoundaryArea.DiskLower

/-! 足够短的径向线只要留在图中，在任意子段上的实际距离均由速度控制。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    {g : E → Form E}

namespace NormalDisk
variable (d : NormalDisk g (extChartAt I p p))

theorem subcost (he : EqOn g (metricIn I p) (range I))
    {v : E} (hv : GoodRay g d.e v)
    (ht : MapsTo (radial d.e v) (Icc 0 1) (extChartAt I p).target)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist ((extChartAt I p).symm (radial d.e v a)) ((extChartAt I p).symm (radial d.e v b))
      ≤ (b-a) * Real.sqrt (g (extChartAt I p p) v v) := by
  let c := radial d.e v
  let φ := extChartAt I p
  let l := fun t : ℝ => a + t * (b-a)
  have h₀ : l 0 = a := by simp [l]
  have h₁ : l 1 = b := by simp [l]
  have hn := sub_nonneg.mpr hab
  have hl : MapsTo l (Icc 0 1) (Icc 0 1) := by
    intro t h
    refine ⟨add_nonneg ha (mul_nonneg h.1 hn),?_⟩
    change a + t*(b-a) ≤ 1
    linarith only [mul_le_of_le_one_left hn h.2,hb]
  have hd : ContDiffOn ℝ 1 (c ∘ l) (Icc 0 1) := by
    intro t h
    have hc : ContDiffAt ℝ 1 l t := contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hs := ((hv _ (hl h)).1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
    exact (hs.comp t (hc.smul contDiffAt_const)).contDiffWithinAt
  have hm : ∀ t ∈ Ioo (0:ℝ) 1, metricIn I p ((c ∘ l) t) (deriv (c ∘ l) t) (deriv (c ∘ l) t) ≤
      ((b-a) * Real.sqrt (g (φ p) v v))^2 := by
    intro t h
    have h' := hl (Ioo_subset_Icc_self h)
    have hL : HasDerivAt l (b-a) t := by
      simpa [l] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    have heq : deriv (c ∘ l) t = (b-a) • radialV d.e v (l t) :=
      ((hv _ h').2.2.1.scomp t hL).deriv
    have ht' : c (l t) ∈ range I := extChartAt_target_subset_range (I:=I) p (ht h')
    rw [heq,Function.comp_apply,← he ht',map_smul,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_pow,Real.sq_sqrt (d.metric.pos.nonneg _)]
    unfold c
    rw [hv.speed d.germ d.metric h']
    exact le_of_eq (by ring)
  have h := travel_bound (I:=I) (p:=p) (mul_nonneg hn (Real.sqrt_nonneg _)) hd (ht.comp hl) hm
  simpa only [Function.comp_apply,h₀,h₁] using h

end NormalDisk
end BoundaryArea.LC
