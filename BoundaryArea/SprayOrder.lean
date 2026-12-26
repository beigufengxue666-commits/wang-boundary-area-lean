import BoundaryArea.GeoSpray

/-! 右端的正则性比度量低一阶。阶数可任取，不要求度量解析。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E} {n : WithTop ℕ∞}

theorem smooth_bilinear_order {F G W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E → F} {b : E → G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (q : F → G → W)
    (hu : ∀ f g d, q (f+g) d = q f d + q g d)
    (hs : ∀ (r : ℝ) f d, q (r • f) d = r • q f d)
    (hv : ∀ f d e, q f (d+e) = q f d + q f e)
    (ht : ∀ f (r : ℝ) d, q f (r • d) = r • q f d) :
    ContDiffAt ℝ n (fun y => q (a y) (b y)) x := by
  let T (f : F) : G →ₗ[ℝ] W := { toFun := q f, map_add' := hv f, map_smul' := ht f }
  let L : F →ₗ[ℝ] G →L[ℝ] W :=
    { toFun := fun f => (T f).toContinuousLinearMap
      map_add' := by intro f g; ext d; exact hu f g d
      map_smul' := by intro r f; ext d; exact hs r f d }
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffAt x ha).clm_apply hb

variable [FiniteDimensional ℝ E]

theorem gamma_order (hp : Positive (g x)) (hg : ContDiffAt ℝ (n+1) g x) :
    ContDiffAt ℝ n (gamma g) x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := hp.equiv
  have ha : ContDiffAt ℝ n ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hb : ContDiffAt ℝ n (fun y => ContinuousLinearMap.inverse (g y)) x :=
    ha.comp x (hg.of_le (by exact le_self_add))
  have hd := hg.fderiv_right (m:=n) le_rfl
  apply smooth_bilinear_order (W:=Symbols E) hb hd (fun D d => (D.postcomp E).comp (low d))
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

theorem spray_order (hp : Positive (g x)) (hg : ContDiffAt ℝ (n+1) g x) (v : E) :
    ContDiffAt ℝ n (spray g) (x,v) := by
  have ha := (gamma_order hp hg).comp (x,v) contDiffAt_fst
  exact contDiffAt_snd.prodMk ((ha.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

end BoundaryArea.LC
