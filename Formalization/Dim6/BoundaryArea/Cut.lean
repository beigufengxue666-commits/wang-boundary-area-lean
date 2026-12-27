import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# 多值点与临界值的零测性
在边界单图或两端的乘积图中使用。T 表示候选最短线的标签空间，
不对标签集要求可数性。只有端点映射的局部坐标图族须可数。
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal
namespace BoundaryArea.Cut
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} {s : Set E} {T : Type*}

def Touch (f : E → ℝ) (z : E) (A : E →L[ℝ] ℝ) : Prop :=
  ∃ g : E → ℝ, g z = f z ∧ f ≤ᶠ[𝓝 z] g ∧ HasFDerivAt g A z

theorem Touch.unique {A : E →L[ℝ] ℝ} (h : Touch f z A) (hd : DifferentiableAt ℝ f z) :
    A = fderiv ℝ f z := by
  obtain ⟨g,hg,hle,hg'⟩ := h
  have hm : IsLocalMin (g-f) z := by
    filter_upwards [hle] with u hu
    change g z - f z ≤ g u - f u
    rw [hg,sub_self]
    exact sub_nonneg.mpr hu
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hg'.sub hd.hasFDerivAt))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] {K : ℝ≥0}

theorem single (hs : IsOpen s) (hl : LipschitzOnWith K f s)
    (R : E → Set T) (A : E → T → E →L[ℝ] ℝ)
    (ha : ∀ z ∈ s, ∀ u ∈ R z, Touch f z (A z u))
    (hi : ∀ z ∈ s, InjOn (A z) (R z)) :
    ∀ᵐ z ∂ν, z ∈ s → (R z).Subsingleton := by
  have h : ∀ᵐ z ∂ν, z ∈ s → DifferentiableWithinAt ℝ f s z :=
    hl.ae_differentiableWithinAt_of_mem_of_real
  filter_upwards [h] with z hz hzs u hu v hv
  have hd := (hz hzs).differentiableAt (hs.mem_nhds hzs)
  exact hi z hzs hu hv (((ha z hzs u hu).unique hd).trans ((ha z hzs v hv).unique hd).symm)

structure Endpoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set E
  X : E → E
  dX : E → E →L[ℝ] E
  diff : ∀ x ∈ D, HasFDerivWithinAt X (dX x) D x

theorem noncritical (p : Endpoint E) :
    ∀ᵐ z ∂ν, ∀ u ∈ p.D, p.X u = z → (p.dX u).det ≠ 0 := by
  let C := {u | u ∈ p.D ∧ (p.dX u).det = 0}
  have he : ν (p.X '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero ν
      (f' := p.dX) (fun u hu => (p.diff u hu.1).mono (fun _ h => h.1)) (fun _ h => h.2)
  have h : ∀ᵐ z ∂ν, z ∉ p.X '' C := by simpa [ae_iff] using he
  filter_upwards [h] with z hz u hu he hd
  exact hz ⟨u,⟨hu,hd⟩,he⟩

theorem regular {ι : Type*} [Countable ι] (hs : IsOpen s) (hl : LipschitzOnWith K f s)
    (R : E → Set T) (A : E → T → E →L[ℝ] ℝ)
    (ha : ∀ z ∈ s, ∀ u ∈ R z, Touch f z (A z u))
    (hi : ∀ z ∈ s, InjOn (A z) (R z)) (p : ι → Endpoint E) :
    ∀ᵐ z ∂ν, z ∈ s → (R z).Subsingleton ∧
      ∀ k, ∀ u ∈ (p k).D, (p k).X u = z → ((p k).dX u).det ≠ 0 := by
  have hh := ae_all_iff.mpr (fun k => noncritical ν (p k))
  filter_upwards [single ν hs hl R A ha hi,hh] with z hz hk hzs
  exact ⟨hz hzs,hk⟩

end BoundaryArea.Cut
