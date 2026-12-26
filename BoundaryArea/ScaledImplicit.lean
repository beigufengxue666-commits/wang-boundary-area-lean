import BoundaryArea.GeoSpray
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! 对 y = b + t • A(y) 使用逆函数定理。减去常项使线性化在 t=0 恰为恒等。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.IVP
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {n : WithTop ℕ∞} {A : E → E} {u : E}

def shifted (A : E → E) (u : E) (p : ℝ × E) :=
  (p.1,p.2 - p.1 • (A p.2 - A u))

theorem shifted_deriv (h : DifferentiableAt ℝ A u) :
    HasFDerivAt (shifted A u) (ContinuousLinearEquiv.refl ℝ (ℝ × E) : (ℝ × E) →L[ℝ] ℝ × E)
      (0,u) := by
  let p : ℝ × E := (0,u)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x:=p)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x:=p)
  have hk := h₁.smul ((h.hasFDerivAt.comp p h₂).sub_const (A u))
  convert h₁.prodMk (h₂.sub hk) using 1
  ext x <;> simp [p]

variable [CompleteSpace E]

theorem scaled_implicit {t : F → ℝ} {b y : F → E} {x : F}
    (hn : 1 ≤ n) (h : ContDiffAt ℝ n A u) (ht : ContDiffAt ℝ n t x)
    (hb : ContDiffAt ℝ n b x) (h₀ : t x = 0) (hu : b x = u)
    (hy : Tendsto y (𝓝 x) (𝓝 u))
    (he : ∀ᶠ z in 𝓝 x, y z = b z + t z • A (y z)) : ContDiffAt ℝ n y x := by
  let p : ℝ × E := (0,u)
  have hr : ContDiffAt ℝ n (shifted A u) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul
      ((h.comp p contDiffAt_snd).sub contDiffAt_const)))
  have hd := shifted_deriv (h.differentiableAt hn)
  let e := hr.toOpenPartialHomeomorph (shifted A u) hd hn
  have hi : ContDiffAt ℝ n e.symm (shifted A u p) := hr.to_localInverse hd hn
  let B := fun z => (t z,b z + t z • A u)
  have hc : ContDiffAt ℝ n B x := ht.prodMk (hb.add (ht.smul contDiffAt_const))
  have hx : B x = shifted A u p := by simp [B,shifted,p,h₀,hu]
  rw [← hx] at hi
  have hv : Tendsto (fun z => (t z,y z)) (𝓝 x) (𝓝 p) :=
    (show Tendsto t (𝓝 x) (𝓝 0) by rw [← h₀]; exact ht.continuousAt).prodMk_nhds hy
  apply (hi.comp x hc).snd.congr_of_eventuallyEq
  filter_upwards [he,hv (e.open_source.mem_nhds (hr.mem_toOpenPartialHomeomorph_source hd hn))]
    with z hz hz'
  have ha : B z = e (t z,y z) := by
    change (t z,b z + t z • A u) = (t z,y z - t z • (A (y z) - A u))
    have hsub : y z - t z • A (y z) = b z := sub_eq_iff_eq_add.mpr hz
    rw [smul_sub,sub_sub_eq_add_sub,add_sub_right_comm,hsub]
  exact (congrArg Prod.snd ((congrArg e.symm ha).trans (e.left_inv hz'))).symm

end BoundaryArea.LC.IVP
