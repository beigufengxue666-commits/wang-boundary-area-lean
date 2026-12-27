import BoundaryArea.PullConnection
import BoundaryArea.TensorSymmetry
import BoundaryArea.GeoSpray

/-! 协变导数自然性蕴含曲率张量和测地线方程的坐标变换律。 -/
noncomputable section
set_option maxHeartbeats 1300000
open Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g k : E → Form E} {T : E → E} {x : E}

theorem Pulls.curvature (hp : Pulls T g k x) (hg : MetricAt g x)
    (hk : MetricAt k (T x)) (ht : ContDiffAt ℝ 3 T x) (u v w : E) :
    tensor k (T x) (partialD u T x) (partialD v T x) (partialD w T x) =
      fderiv ℝ T x (tensor g x u v w) := by
  have h₂ : ContDiffAt ℝ 2 T x := ht.of_le (by norm_num)
  let W := fun _ : E => w
  have hpush (i j : E) :
      nabla k T i (nabla k T j (partialD w T)) x =
      fderiv ℝ T x (nabla g id i (nabla g id j W) x) := by
    have he : nabla k T j (partialD w T) =ᶠ[𝓝 x]
        fun y => fderiv ℝ T y (nabla g id j W y) := by
      have hp' : ∀ᶠ y in 𝓝 x, Pulls T g k y := eventually_eventually_nhds.mpr hp
      filter_upwards [hp',hg.eventually,ht.continuousAt.eventually hk.eventually,
        h₂.eventually (by simp)] with y hpy hgy hky hty
      exact hpy.push hgy hky hty (differentiableAt_const w) j
    rw [nabla_local he k T i]
    exact hp.push hg hk h₂ ((nabla_diff (z:=x) (c:=id) (W:=W) hg
      contDiffAt_id contDiffAt_const j).differentiableAt le_rfl) i
  have hs := nabla_commute hk h₂ (partialD_two w ht) u v
  have hr := nabla_commute (z:=x) (c:=id) (W:=W) hg contDiffAt_id contDiffAt_const u v
  have h₀ (i : E) : partialD i (id : E → E) x = i := by simp [partialD]
  rw [h₀,h₀] at hr
  rw [hpush,hpush,← map_sub,hr] at hs
  exact hs.symm

theorem Pulls.geodesic {c V : ℝ → E} {t : ℝ} (hp : Pulls T g k (c t))
    (hg : MetricAt g (c t)) (hk : MetricAt k (T (c t))) (ht : ContDiffAt ℝ 2 T (c t))
    (h : GeodesicAt g c V t) :
    GeodesicAt k (T ∘ c) (fun s => fderiv ℝ T (c s) (V s)) t := by
  have h₁ := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h.1
  have h₂ := ((ht.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hv := (h₂.comp_hasDerivAt t h.1).clm_apply h.2
  refine ⟨h₁,?_⟩
  have he := hp.connection hg hk ht (V t) (V t)
  rw [nabla,partialD_twice _ _ ht] at he
  simp only [Function.comp_apply,map_neg,← he,partialD] at hv
  have ha (a b : E) : a + -(a+b) = -b := by abel
  rw [ha] at hv
  exact hv

end BoundaryArea.LC
