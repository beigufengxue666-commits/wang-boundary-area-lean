import BoundaryArea.HalfSpray
import BoundaryArea.PicardLocal
import BoundaryArea.StandardFour

/-! 标准半空间的边界点和严格向内的任意初速度，产生短时进入内部的坐标测地线。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four

theorem enters {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (hz : f 0 = 0) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  have ht := hf.tendsto_slope_zero_right.eventually (eventually_gt_nhds ha)
  filter_upwards [ht,self_mem_nhdsWithin] with t he hp
  have h₀ : 0 < t := hp
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at he
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h₀.le) hn)) he

local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 1 M] [RiemannianBundle (fun x : M => TangentSpace I4 x)]
    [IsContMDiffRiemannianBundle I4 2 (Space 4) (fun x : M => TangentSpace I4 x)]

theorem inward_geodesic (p : (I4).boundary M) (w : TangentSpace I4 (p:M))
    (hw : inner ℝ (height4.normal (p:M)) w < 0) :
    let x := extChartAt I4 (p:M) (p:M)
    let g := metricIn I4 (p:M)
    let u := coframe I4 (p:M) w
    ∃ c v : ℝ → Space 4, c 0 = x ∧ v 0 = u ∧ HasDerivAt c u 0 ∧
      HasDerivAt v (-gammaOn g (range I4) x u u) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ (extChartAt I4 (p:M)).target ∧
        (extChartAt I4 (p:M)).symm (c t) ∈ (I4).interior M ∧ GeodesicAt g c v t := by
  let x := extChartAt I4 (p:M) (p:M)
  let g := metricIn I4 (p:M)
  let u := coframe I4 (p:M) w
  have hx : x ∈ range I4 := mem_range_self _
  have h₀ : height4.h x = 0 := height4.zero_height p
  have h₁ : 0 < height4.h u := by
    rw [Height.normal_inner,neg_lt_zero] at hw
    exact pos_of_mul_pos_right hw (by positivity)
  let n := EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hn : height4.h n = 1 := by
    change EuclideanSpace.single (0:Fin 4) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  obtain ⟨F,U,K,hU,hK,hF⟩ := extend_spray (metricIn_smooth I4 (p:M))
    ((positive_in I4 (p:M)).self_of_nhdsWithin hx) (I4).uniqueDiffOn hx u
    (I4).convex_range height4.h n hn height4.model
  obtain ⟨q,hq,hd⟩ := picard_local hU hK
  let c := fun t => (q t).1
  let v := fun t => (q t).2
  have H (t : ℝ) (ht : HasDerivAt q (F (q t)) t) (hc : c t ∈ range I4) :
      HasDerivAt c (v t) t ∧ HasDerivAt v (-gammaOn g (range I4) (c t) (v t) (v t)) t := by
    rw [hF (q t) hc] at ht
    exact ⟨(ContinuousLinearMap.fst ℝ (Space 4) (Space 4)).hasFDerivAt.comp_hasDerivAt t ht,
      (ContinuousLinearMap.snd ℝ (Space 4) (Space 4)).hasFDerivAt.comp_hasDerivAt t ht⟩
  have hc : c 0 = x := congrArg Prod.fst hq
  have hv : v 0 = u := congrArg Prod.snd hq
  have hs := H 0 hd.self_of_nhds (hc.symm ▸ hx)
  rw [hc,hv] at hs
  refine ⟨c,v,hc,hv,hs.1,hs.2,?_⟩
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < height4.h (c t) :=
    enters (height4.h.hasFDerivAt.comp_hasDerivAt 0 hs.1) (by simp only [hc,h₀]) h₁
  have hT : Tendsto c (𝓝[>] 0) (𝓝[range I4] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← hc]; exact hs.1.continuousAt.continuousWithinAt
    · rw [height4.model]; exact hi.mono fun _ h => h.le
  filter_upwards [hi,hd.filter_mono nhdsWithin_le_nhds,
    hT.eventually (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))] with t hpos ht htar
  have hy : c t ∈ interior (range I4) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos
  have hgeo := H t ht (interior_subset hy)
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hy)] at hgeo
  refine ⟨htar,chart_interior ((extChartAt I4 (p:M)).map_target htar) ?_,hgeo⟩
  rw [(extChartAt I4 (p:M)).right_inv htar]
  exact hy

end BoundaryArea.LC
