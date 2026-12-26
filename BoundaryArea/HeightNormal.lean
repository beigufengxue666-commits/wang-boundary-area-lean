import BoundaryArea.BoundarySymmetry

/-! 半空间模型的外法向。高度函数向内为正，故取其度量梯度的负方向。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
open Manifold Set Filter Bundle Topology InnerProductSpace Submodule
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem symmetric_on (h : ContDiffWithinAt ℝ 2 g S x)
    (hp : ∀ᶠ y in 𝓝[S] x, Positive (g y)) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hd : x ∈ closure (interior S)) (u v : E) :
    gammaOn g S x u v = gammaOn g S x v u := by
  haveI : (𝓝[interior S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hd
  have ha := (regularOn h (hp.self_of_nhdsWithin hx) hu hx).continuousWithinAt
  have hc (a b : E) : ContinuousWithinAt (fun y => gammaOn g S y a b) (interior S) x :=
    ((ha.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const).mono interior_subset
  apply tendsto_nhds_unique_of_eventuallyEq (hc u v) (hc v u)
  have h₁ := h.eventually (by simp)
  rw [insert_eq_of_mem hx] at h₁
  have h₂ : ∀ᶠ y in 𝓝[S] x, ∀ᶠ z in 𝓝[S] y, Positive (g z) :=
    eventually_eventually_nhdsWithin.mpr hp
  have hm : 𝓝[interior S] x ≤ 𝓝[S] x := nhdsWithin_mono _ interior_subset
  filter_upwards [h₁.filter_mono hm,h₂.filter_mono hm,self_mem_nhdsWithin]
    with y hy hpy hiy
  have hn : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hiy
  rw [gammaOn_eq hn]
  exact (metricAt_interior hy hpy hn).symm u v

end BoundaryArea.LC

namespace BoundaryArea.Four
open Intrinsic LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

structure Height (I : ModelWithCorners ℝ (Space 4) H) where
  h : Space 4 →L[ℝ] ℝ
  nonzero : h ≠ 0
  model : range I = {x | 0 ≤ h x}

namespace Height
variable (b : Height I) (p : M)

theorem tangent_dim (I : ModelWithCorners ℝ (Space 4) H)
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)] (y : M) :
    Module.finrank ℝ (TangentSpace I y) = 3 + 1 := by
  rw [(coframe I y).toLinearEquiv.finrank_eq]
  simp [Space]

def raw (b : Height I) (p : M) : TangentSpace I p :=
  (coframe I p).symm (ContinuousLinearMap.inverse (metricIn I p (extChartAt I p p)) (-b.h))

theorem raw_inner (v : TangentSpace I p) :
    inner ℝ (b.raw p) v = -b.h (coframe I p v) := by
  have h₀ : extChartAt I p p ∈ range I := mem_range_self _
  obtain ⟨e,he⟩ := ((positive_in I p).self_of_nhdsWithin h₀).equiv
  rw [← metric_center I p,raw,ContinuousLinearEquiv.apply_symm_apply,he,
    ContinuousLinearMap.inverse_equiv]
  exact congrArg (fun L : Space 4 →L[ℝ] ℝ => L (coframe I p v)) (e.apply_symm_apply (-b.h))

theorem raw_ne : b.raw p ≠ 0 := by
  intro he
  apply b.nonzero
  ext u
  have hv := b.raw_inner p ((coframe I p).symm u)
  rw [he,inner_zero_left,ContinuousLinearEquiv.apply_symm_apply] at hv
  exact neg_eq_zero.mp hv.symm

def normal (b : Height I) (p : M) := ‖b.raw p‖⁻¹ • b.raw p

theorem unit : ‖b.normal p‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (b.raw_ne p))]

theorem normal_inner (v : TangentSpace I p) :
    inner ℝ (b.normal p) v = - (‖b.raw p‖⁻¹ * b.h (coframe I p v)) := by
  rw [normal,real_inner_smul_left,b.raw_inner,mul_neg]

def basis (b : Height I) (x : I.boundary M) :
    OrthonormalBasis (Fin 3) ℝ (PlaneAt x (b.normal (x:M))) :=
  haveI : Fact (Module.finrank ℝ (TangentSpace I (x:M)) = 3 + 1) := ⟨tangent_dim I (x:M)⟩
  OrthonormalBasis.fromOrthogonalSpanSingleton 3 (by
    intro h
    have hc := b.unit (x:M)
    rw [h,norm_zero] at hc
    exact zero_ne_one hc)

end Height
end BoundaryArea.Four
