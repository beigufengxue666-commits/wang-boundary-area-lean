import BoundaryArea.DiskMap
import BoundaryArea.InwardSection

/-! 固定同一个延拓度量和同一个指数图，按任一内向单位方向构造角变分。 -/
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


variable {p : (𝓡∂ 4).boundary M} {G : Space 4 → Form (Space 4)}
    [IsContMDiffRiemannianBundle (𝓡∂ 4) 2 (Space 4)
      (fun y : M => TangentSpace (𝓡∂ 4) y)]
    (d : NormalDisk G (InwardFlow.base p)) (L : Space 4 ≃L[ℝ] Space 4)

theorem directed_launch
    (he : EqOn G (metricIn (𝓡∂ 4) (p:M)) (range (𝓡∂ 4)))
    (hg : ContDiffAt ℝ 4 G (InwardFlow.base p))
    (hL : ∀ a b, G (InwardFlow.base p) (L a) (L b) = inner ℝ a b)
    {θ : Space 4} (hu : ‖θ‖ = 1) (hv : 0 < height4.h (L θ)) :
    ∃ (w : TangentSpace (𝓡∂ 4) (p:M)) (f : InwardFlow p w) (a : f.Chart θ),
      a.endpoint = d.map L ∧ a.metric = pulledMetric G (d.map L) := by
  let x := InwardFlow.base p
  let w := (coframe (𝓡∂ 4) (p:M)).symm (L θ)
  let v := coframe (𝓡∂ 4) (p:M) w
  have ha : L θ = v := ((coframe (𝓡∂ 4) (p:M)).apply_symm_apply (L θ)).symm
  rw [ha] at hv
  have hd := d.metric
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=3) (by decide) hd.pos (by norm_num; exact hg) v
  norm_num only [Nat.cast_ofNat] at hΦ
  have hr := hΦ.mono fun _ h => h.2
  have hc : ContinuousAt Φ ((x,v),0) := hΦ.self_of_nhds.1.continuousAt
  have ht : Tendsto (fun z => (Φ z).1) (𝓝 ((x,v),0)) (𝓝 x) := by
    have h₀ : Φ ((x,v),0) = (x,v) := hr.self_of_nhds.1
    simpa only [h₀] using hc.fst.tendsto
  have htar : ∀ᶠ y in 𝓝 x, y ∈ range (𝓡∂ 4) → y ∈ (extChartAt (𝓡∂ 4) (p:M)).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))

  have hin : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)),
      0 ≤ height4.h z.1.1 → 0 < z.2 → follows (𝓡∂ 4) (p:M) Φ z := by
    filter_upwards [hΦ,inward_uniform hv hc hr,ht.eventually htar,ht.eventually hd.eventually]
      with z hz hi hp hm
    intro h₀ h₁
    have h₂ : (Φ z).1 ∈ interior (range (𝓡∂ 4)) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hi h₀ h₁
    exact follows_of_extension he (hp (interior_subset h₂)) h₂ hm hz.2
  have hn : Module.finrank ℝ (Space 4) = 3+1 := by simp [Space]
  obtain ⟨u,ho⟩ := complete_direction hu hn
  let e := fun i => L (u i)
  have heq (i : Fin 4) : (Fin.cons v e : Fin 4 → Space 4) i =
      L ((Fin.cons θ u : Fin 4 → Space 4) i) := by
    cases i using Fin.cases <;> simp [e,ha]
  have hb : Ortho (G x) (Fin.cons v e) := by
    intro i j
    rw [heq,heq,hL]
    exact orthonormal_iff_ite.mp ho i j
  obtain ⟨F,hf⟩ := launch_frame hd hb hΦ
  let f : InwardFlow p w := ⟨G,Φ,e,F,he,hg.of_le (by norm_num),hf,hin⟩
  have hs : HasStrictFDerivAt d.e (ContinuousLinearMap.id ℝ (Space 4)) 0 := by
    rw [← (d.germ.derivative hd (d.smooth.differentiableAt (by norm_num))).fderiv]
    exact d.smooth.hasStrictFDerivAt (by norm_num)
  let a : f.Chart θ := ⟨u,L,d.e,ho,ha,fun _ => rfl,hL,d.source,d.germ,
    d.smooth.of_le (by norm_num),d.inverse.of_le (by norm_num),hs⟩
  exact ⟨w,f,a,rfl,rfl⟩

end BoundaryArea.LC
