import BoundaryArea.MetricExtension
import BoundaryArea.VelocityHeight
import BoundaryArea.ChartGeodesic

/-! 真实半空间图上的联合正则测地线流。初始位置与初始速度允许同时变化。 -/
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]

abbrev Phase4 := (Space 4 × Space 4) × ℝ
abbrev Flow4 := Phase4 → Space 4 × Space 4

def follows {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Space 4) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] (p : M)
    (Φ : Flow4) (z : Phase4) : Prop :=
  let φ := extChartAt I p
  let f := fun t => φ.symm (Φ (z.1,t)).1
  let V := fun t => liftAt I p (f t) (Φ (z.1,t)).2
  (Φ z).1 ∈ φ.target ∧ f z.2 ∈ I.interior M ∧ InCharts I f V z.2

theorem follows_of_extension [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
    (fun y : M => TangentSpace (𝓡∂ 4) y)] {p : M}
    {G : Space 4 → Form (Space 4)} {Φ : Flow4} {z : Phase4}
    (he : EqOn G (metricIn (𝓡∂ 4) p) (range (𝓡∂ 4)))
    (hp : (Φ z).1 ∈ (extChartAt (𝓡∂ 4) p).target)
    (hi : (Φ z).1 ∈ interior (range (𝓡∂ 4))) (hd : MetricAt G (Φ z).1)
    (hr : Runs G Φ z) : follows (𝓡∂ 4) p Φ z := by
  let φ := extChartAt (𝓡∂ 4) p
  have h₀ : φ.symm (Φ z).1 ∈ (𝓡∂ 4).interior M := by
    apply chart_interior (φ.map_target hp)
    rw [φ.right_inv hp]
    exact hi
  have hh := gamma_extension he (𝓡∂ 4).uniqueDiffOn (interior_subset hi) hd
  rw [gammaOn_eq (mem_interior_iff_mem_nhds.mp hi)] at hh
  refine ⟨hp,h₀,geodesic_in_charts hp h₀ ⟨hr.2.1,?_⟩⟩
  change HasDerivAt (fun s => (Φ (z.1,s)).2)
    (-gamma (metricIn (𝓡∂ 4) p) (Φ z).1 (Φ z).2 (Φ z).2) z.2
  rw [hh]
  exact hr.2.2

theorem boundary_flow {n : ℕ} (hn : 1 ≤ n)
    [IsContMDiffRiemannianBundle (𝓡∂ 4) (↑(n+1 : ℕ)) (Space 4)
      (fun y : M => TangentSpace (𝓡∂ 4) y)]
    (p : (𝓡∂ 4).boundary M) (w : TangentSpace (𝓡∂ 4) (p:M))
    (hw : inner ℝ (height4.normal (p:M)) w < 0) :
    let x := extChartAt (𝓡∂ 4) (p:M) (p:M)
    let v := coframe (𝓡∂ 4) (p:M) w
    ∃ (G : Space 4 → Form (Space 4)) (Φ : Flow4),
      EqOn G (metricIn (𝓡∂ 4) (p:M)) (range (𝓡∂ 4)) ∧ MetricAt G x ∧
      ContDiffAt ℝ (↑(n+1 : ℕ)) G x ∧
      ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ n Φ z ∧ Runs G Φ z ∧
        (0 ≤ height4.h z.1.1 → 0 < z.2 → follows (𝓡∂ 4) (p:M) Φ z) := by
  let x := extChartAt (𝓡∂ 4) (p:M) (p:M)
  let v := coframe (𝓡∂ 4) (p:M) w
  have hk : 2 ≤ n+1 := by omega
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
      (fun y : M => TangentSpace (𝓡∂ 4) y) :=
    IsContMDiffRiemannianBundle.of_le (n:=↑(n+1 : ℕ)) (by exact_mod_cast hk)
  obtain ⟨G,he,hg,hd⟩ := chart_extension hk p
  have hg' := hg
  rw [Nat.cast_succ] at hg'
  obtain ⟨Φ,hΦ⟩ := geodesic_flow hn hd.pos hg' v
  have hr := hΦ.mono fun _ h => h.2
  have hv : 0 < height4.h v := by
    rw [Height.normal_inner,neg_lt_zero] at hw
    exact pos_of_mul_pos_right hw (by positivity)
  have hc : ContinuousAt Φ ((x,v),0) := hΦ.self_of_nhds.1.continuousAt
  have ht : Tendsto (fun z => (Φ z).1) (𝓝 ((x,v),0)) (𝓝 x) := by
    have h₀ : Φ ((x,v),0) = (x,v) := hr.self_of_nhds.1
    simpa only [h₀] using hc.fst.tendsto
  have htar : ∀ᶠ y in 𝓝 x, y ∈ range (𝓡∂ 4) → y ∈ (extChartAt (𝓡∂ 4) (p:M)).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))
  refine ⟨G,Φ,he,hd,hg,?_⟩
  filter_upwards [hΦ,inward_uniform hv hc hr,ht.eventually htar,ht.eventually hd.eventually]
    with z hz hi hp hm
  refine ⟨hz.1,hz.2,?_⟩
  intro h₀ h₁
  have h₂ : (Φ z).1 ∈ interior (range (𝓡∂ 4)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hi h₀ h₁
  exact follows_of_extension he (hp (interior_subset h₂)) h₂ hm hz.2

end BoundaryArea.LC
