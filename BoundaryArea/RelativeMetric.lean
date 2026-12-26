import BoundaryArea.ChartMetric
import BoundaryArea.BundleSmooth
import BoundaryArea.MetricOperator

/-! 带边图中的相对导数及其连续性。 -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
open ContinuousLinearMap Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {S : Set E}

theorem smooth_bilinearWithin {F G W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E → F} {b : E → G}
    (ha : ContDiffWithinAt ℝ 1 a S x) (hb : ContDiffWithinAt ℝ 1 b S x) (q : F → G → W)
    (hu : ∀ f g d, q (f+g) d = q f d + q g d)
    (hs : ∀ (r : ℝ) f d, q (r • f) d = r • q f d)
    (hv : ∀ f d e, q f (d+e) = q f d + q f e)
    (ht : ∀ f (r : ℝ) d, q f (r • d) = r • q f d) :
    ContDiffWithinAt ℝ 1 (fun y => q (a y) (b y)) S x := by
  let T (f : F) : G →ₗ[ℝ] W := { toFun := q f, map_add' := hv f, map_smul' := ht f }
  let L : F →ₗ[ℝ] G →L[ℝ] W :=
    { toFun := fun f => (T f).toContinuousLinearMap
      map_add' := by intro f g; ext d; exact hu f g d
      map_smul' := by intro r f; ext d; exact hs r f d }
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffWithinAt ha).clm_apply hb

variable [FiniteDimensional ℝ E]

theorem regularOn (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) :
    ContDiffWithinAt ℝ 1 (gammaOn g S) S x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := p.equiv
  have ha : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hb : ContDiffWithinAt ℝ 1 (fun y => ContinuousLinearMap.inverse (g y)) S x :=
    ha.comp_contDiffWithinAt x (h.of_le (by norm_num))
  have hd := h.fderivWithin_right (m:=1) hu (by norm_num) hx
  apply smooth_bilinearWithin (W:=Symbols E) hb hd (fun D d => (D.postcomp E).comp (low d))
  · intro D K d; ext u v; rfl
  · intro r D d; ext u v; rfl
  · intro D d e
    have he : low (d+e) = low d + low e := by
      ext u v w
      simp only [low_eq,add_apply]
      ring
    ext u v
    change D (low (d+e) u v) = D (low d u v) + D (low e u v)
    rw [he,add_apply,add_apply,map_add]
  · intro D r d
    have he : low (r • d) = r • low d := by
      ext u v w
      change low (r • d) u v w = r * low d u v w
      rw [low_eq,low_eq]
      change (1/2:ℝ)*(r*d u v w + r*d v u w - r*d w u v) = _
      ring
    ext u v
    change D (low (r • d) u v) = r • D (low d u v)
    rw [he,← map_smul]; rfl

theorem continuous_curvatureOn (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (u v w : E) :
    ContinuousWithinAt (fun y => curvatureOn g S y u v w) S x := by
  have ht := regularOn h p hu hx
  have ha := ht.continuousWithinAt
  have hb := (ht.fderivWithin_right (m:=0) hu (by simp) hx).continuousWithinAt
  simp only [curvatureOn,curvature_eq]
  have ha' (a b : E) := (ha.clm_apply (continuousWithinAt_const (b:=a))).clm_apply
    (continuousWithinAt_const (b:=b))
  have hb' (a b : E) := ((hb.clm_apply (continuousWithinAt_const (b:=a))).clm_apply
    (continuousWithinAt_const (b:=b))).clm_apply (continuousWithinAt_const (b:=w))
  exact ((hb' u v).add ((ha.clm_apply continuousWithinAt_const).clm_apply (ha' v w))).sub
    ((hb' v u).add ((ha.clm_apply continuousWithinAt_const).clm_apply (ha' u w)))

end BoundaryArea.LC
