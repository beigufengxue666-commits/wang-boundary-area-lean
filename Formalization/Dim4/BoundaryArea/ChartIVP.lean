import BoundaryArea.ActualVelocity
import BoundaryArea.GeoDependence

/-! 任意参考时刻的局部初值唯一性及时间平移。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {c v a b : ℝ → E} {t : ℝ}

theorem GeodesicAt.phase (h : GeodesicAt g c v t) :
    HasDerivAt (fun s => (c s,v s)) (spray g (c t,v t)) t :=
  h.1.prodMk h.2

theorem GeodesicAt.move {s u : ℝ} (h : GeodesicAt g c v (s-u)) :
    GeodesicAt g (fun r => c (r-u)) (fun r => v (r-u)) s := by
  have hd := (hasDerivAt_id' s).sub_const u
  exact ⟨by simpa only [one_smul] using h.1.scomp s hd,
    by simpa only [one_smul] using h.2.scomp s hd⟩

theorem GeodesicAt.scale {s u : ℝ} (h : GeodesicAt g c v (s*u)) :
    GeodesicAt g (fun r => c (r*u)) (fun r => u • v (r*u)) s := by
  have hd : HasDerivAt (fun r => r*u) u s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const u
  refine ⟨h.1.scomp s hd,?_⟩
  have hh := (h.2.scomp s hd).const_smul u
  simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_neg] using hh

theorem chart_ivp [FiniteDimensional ℝ E] (hg : MetricAt g (c t))
    (hc : ∀ᶠ s in 𝓝 t, GeodesicAt g c v s)
    (ha : ∀ᶠ s in 𝓝 t, GeodesicAt g a b s)
    (he : c t = a t) (hf : v t = b t) : c =ᶠ[𝓝 t] a := by
  let P := fun s : ℝ => (c (s+t),v (s+t))
  let Q := fun s : ℝ => (a (s+t),b (s+t))
  have hu : Tendsto (fun s : ℝ => s+t) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_id.add (continuous_const (y:=t))).tendsto (0:ℝ)
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt P (spray g (P s)) s := by
    filter_upwards [hu.eventually hc] with s hs
    simpa only [one_smul] using hs.phase.scomp s ((hasDerivAt_id' s).add_const t)
  have hq : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt Q (spray g (Q s)) s := by
    filter_upwards [hu.eventually ha] with s hs
    simpa only [one_smul] using hs.phase.scomp s ((hasDerivAt_id' s).add_const t)
  have hm := hg.local_unique (v t) P Q (by simp [P]) (by simp [Q,he,hf]) hp hq
  have hv : Tendsto (fun s => s-t) (𝓝 t) (𝓝 (0:ℝ)) := by
    simpa using (continuous_id.sub (continuous_const (y:=t))).tendsto t
  filter_upwards [hv.eventually hm] with s hs
  simpa only [P,Q,sub_add_cancel] using congrArg Prod.fst hs

end BoundaryArea.LC
