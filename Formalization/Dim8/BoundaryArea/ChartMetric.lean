import BoundaryArea.Koszul

/-! 局部光滑正定度量 g。使用开图上真实的一、二阶 Fréchet 导数。 -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
open ContinuousLinearMap Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x : E}

structure MetricAt (g : E → Form E) (x : E) : Prop where
  smooth : ContDiffAt ℝ 2 g x
  positive : ∀ᶠ y in 𝓝 x, Positive (g y)

def gamma (g : E → Form E) (x : E) : Symbols E :=
  symbols (g x) (fderiv ℝ g x)

theorem MetricAt.pos (h : MetricAt g x) : Positive (g x) := h.positive.self_of_nhds

theorem MetricAt.eventually (h : MetricAt g x) : ∀ᶠ y in 𝓝 x, MetricAt g y := by
  filter_upwards [h.smooth.eventually (by simp),eventually_eventually_nhds.mpr h.positive]
    with y hy hp
  exact ⟨hy,hp⟩

theorem MetricAt.dg (h : MetricAt g x) : SymmetricD (fderiv ℝ g x) := by
  have h₁ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have eval (u v : E) :
      HasFDerivAt (fun t => g t u v) (((fderiv ℝ g x).flip u).flip v) x := by
    simpa using (h₁.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  intro z u v
  have he : (fun t => g t u v) =ᶠ[𝓝 x] (fun t => g t v u) :=
    h.positive.mono fun _ hp => hp.symm _ _
  have ht := (eval u v).unique ((eval v u).congr_of_eventuallyEq he)
  exact congrArg (fun A : E →L[ℝ] ℝ => A z) ht

theorem MetricAt.symm (h : MetricAt g x) (u v : E) :
    gamma g x u v = gamma g x v u := torsion _ h.dg _ _

theorem smooth_bilinear {F G W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E → F} {b : E → G}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (q : F → G → W)
    (hu : ∀ f g d, q (f+g) d = q f d + q g d)
    (hs : ∀ (r : ℝ) f d, q (r • f) d = r • q f d)
    (hv : ∀ f d e, q f (d+e) = q f d + q f e)
    (ht : ∀ f (r : ℝ) d, q f (r • d) = r • q f d) :
    ContDiffAt ℝ 1 (fun y => q (a y) (b y)) x := by
  let T (f : F) : G →ₗ[ℝ] W := { toFun := q f, map_add' := hv f, map_smul' := ht f }
  let L : F →ₗ[ℝ] G →L[ℝ] W :=
    { toFun := fun f => (T f).toContinuousLinearMap
      map_add' := by intro f g; ext d; exact hu f g d
      map_smul' := by intro r f; ext d; exact hs r f d }
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffAt x ha).clm_apply hb

variable [FiniteDimensional ℝ E]

theorem MetricAt.rule (h : MetricAt g x) (u v w : E) :
    fderiv ℝ g x u v w = g x (gamma g x u v) w + g x v (gamma g x u w) :=
  compatible h.pos h.dg u v w

theorem MetricAt.regular (h : MetricAt g x) : ContDiffAt ℝ 1 (gamma g) x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := h.pos.equiv
  have ha : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hb : ContDiffAt ℝ 1 (fun y => ContinuousLinearMap.inverse (g y)) x :=
    ha.comp x (h.smooth.of_le (by norm_num))
  have hd := h.smooth.fderiv_right (m:=1) (by norm_num)
  apply smooth_bilinear (W:=Symbols E) hb hd (fun D d => (D.postcomp E).comp (low d))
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

end BoundaryArea.LC
