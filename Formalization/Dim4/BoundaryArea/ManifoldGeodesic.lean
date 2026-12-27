import BoundaryArea.ChartGeodesic

/-! 从内点或向内的边界初值构造 M 中的曲线。初速度在首选图内核对，
正时间的测地线方程在每个含当前点的图中成立。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold I4 3 M] [RiemannianBundle (fun x : M => TangentSpace I4 x)]
    [IsContMDiffRiemannianBundle I4 2 (Space 4) (fun x : M => TangentSpace I4 x)]

theorem manifold_inward (p : (I4).boundary M) (w : TangentSpace I4 (p:M))
    (hw : inner ℝ (height4.normal (p:M)) w < 0) :
    ∃ (f : ℝ → M) (V : ∀ t, TangentSpace I4 (f t)), f 0 = (p:M) ∧
      (trivAt I4 (p:M)).continuousLinearMapAt ℝ (f 0) (V 0) = coframe I4 (p:M) w ∧
      HasDerivWithinAt (extChartAt I4 (p:M) ∘ f) (coframe I4 (p:M) w) (Ioi 0) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ (I4).interior M ∧ InCharts I4 f V t := by
  obtain ⟨c,v,hc,hv,hd,_,h⟩ := inward_geodesic p w hw
  let f := (extChartAt I4 (p:M)).symm ∘ c
  let V := fun t => liftAt I4 (p:M) (f t) (v t)
  have hf : f 0 = (p:M) := by
    rw [show f 0 = (extChartAt I4 (p:M)).symm (c 0) from rfl,hc,
      (extChartAt I4 (p:M)).left_inv (mem_extChartAt_source _)]
  refine ⟨f,V,hf,?_,?_,?_⟩
  · have h₀ : f 0 ∈ (trivAt I4 (p:M)).baseSet := by
      rw [hf]; exact FiberBundle.mem_baseSet_trivializationAt _ _ _
    exact ((trivAt I4 (p:M)).continuousLinearMapAt_symmL (R:=ℝ) h₀ (v 0)).trans hv
  · apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · exact h.mono fun t ht => (extChartAt I4 (p:M)).right_inv ht.1
    · rw [Function.comp_apply,hf,hc]
  · exact h.mono fun _ ht => ⟨ht.2.1,geodesic_in_charts ht.1 ht.2.1 ht.2.2⟩

theorem manifold_interior {p : M} (hp : p ∈ (I4).interior M) (w : TangentSpace I4 p) :
    ∃ (f : ℝ → M) (V : ∀ t, TangentSpace I4 (f t)), f 0 = p ∧
      (trivAt I4 p).continuousLinearMapAt ℝ (f 0) (V 0) = coframe I4 p w ∧
      ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ (I4).interior M ∧ InCharts I4 f V t := by
  obtain ⟨c,v,hc,hv,ε,hε,hs⟩ := local_geodesic I4 hp w
  let f := (extChartAt I4 p).symm ∘ c
  let V := fun t => liftAt I4 p (f t) (v t)
  have hf : f 0 = p := by
    rw [show f 0 = (extChartAt I4 p).symm (c 0) from rfl,hc,
      (extChartAt I4 p).left_inv (mem_extChartAt_source _)]
  refine ⟨f,V,hf,?_,?_⟩
  · have h₀ : f 0 ∈ (trivAt I4 p).baseSet := by
      rw [hf]; exact FiberBundle.mem_baseSet_trivializationAt _ _ _
    exact ((trivAt I4 p).continuousLinearMapAt_symmL (R:=ℝ) h₀ (v 0)).trans hv
  · have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε,hε⟩
    have hi : c 0 ∈ interior (range I4) := by rw [hc]; exact hp
    have ht := (hs 0 h₀).1.1.continuousAt
    filter_upwards [Ioo_mem_nhds h₀.1 h₀.2,ht.preimage_mem_nhds (isOpen_interior.mem_nhds hi)]
      with t h₁ h₂
    obtain ⟨hg,_,hy⟩ := hs t h₁
    have hh : f t ∈ (I4).interior M := by
      apply chart_interior ((extChartAt I4 p).map_target hy)
      rw [(extChartAt I4 p).right_inv hy]
      exact h₂
    exact ⟨hh,geodesic_in_charts hy hh hg⟩

end BoundaryArea.LC
