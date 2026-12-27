import BoundaryArea.AlignFrame
import BoundaryArea.Exponential
import BoundaryArea.ExpPolar

/-! 同一个原点附近的指数映射实现实际初始方向和局部径向度量。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Matrix
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {θ : U} {u : Fin m → U} {v : E} {e : Fin m → E}

variable {x : E} {Φ : (E × E) × ℝ → E × E} {L : U →L[ℝ] E} {s : ℝ}

variable {g : E → Form E} {F : Fin m → ℝ → E} {f : E → E}

structure NormalData (g : E → Form E) (x v : E) (e : Fin m → E)
    (θ : U) where
  u : Fin m → U
  L : U ≃L[ℝ] E
  f : OpenPartialHomeomorph E E
  axes : Orthonormal ℝ (Fin.cons θ u : Fin (m+1) → U)
  axis : L θ = v
  side : ∀ j, L (u j) = e j
  isometry : ∀ a b, g x (L a) (L b) = inner ℝ a b
  zero : (0:E) ∈ f.source
  germ : ExpGerm g x f
  smooth : ContDiffAt ℝ 1 f 0
  inverse : ContDiffAt ℝ 1 f.symm x
  strict : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]

theorem normal_data (hg : MetricAt g x) (hd : Module.finrank ℝ E = m+1)
    (hu : Module.finrank ℝ U = m+1) (ho : Orthonormal ℝ (Fin.cons θ u : Fin (m+1) → U))
    (he : Ortho (g x) (Fin.cons v e)) : Nonempty (NormalData g x v e θ) := by
  obtain ⟨L,hL,hg'⟩ := aligned_equiv hu hd
    (show Ortho (innerSL ℝ) (Fin.cons θ u) from orthonormal_iff_ite.mp ho) he
  obtain ⟨f,h₀,hf,hc,hi,hs⟩ := hg.normal_chart
  exact ⟨⟨u,L,f,ho,by simpa only [Fin.cons_zero] using hL 0,
    fun j => by simpa only [Fin.cons_succ] using hL j.succ,hg',h₀,hf,hc,hi,hs⟩⟩

namespace NormalData
variable (a : NormalData g x v e θ)
def endpoint := a.f ∘ (a.L : U →L[ℝ] E)
def metric := pulledMetric g a.endpoint

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem at_zero : a.endpoint 0 = x := by rw [endpoint,Function.comp_apply,map_zero,a.germ.origin]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem initial_metric (b c : U) : a.metric 0 b c = inner ℝ b c :=
  pull_zero (L:=a.L.toContinuousLinearMap) a.germ a.strict a.isometry b c

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem initial_derivative : HasStrictFDerivAt a.endpoint (a.L : U →L[ℝ] E) 0 := by
  have hd : HasStrictFDerivAt a.f (ContinuousLinearMap.id ℝ E) (a.L 0) := by
    rw [map_zero]; exact a.strict
  exact hd.comp _ (a.L : U →L[ℝ] E).hasStrictFDerivAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem ray (hr : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 1 Φ z ∧ Runs g Φ z) :
    ∀ᶠ t in 𝓝 (0:ℝ), a.endpoint (t • θ) = track Φ x v t := by
  have ht : Tendsto (fun t : ℝ => (v,t)) (𝓝 (0:ℝ)) (𝓝 (v,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (a.germ.agrees hr)] with t hh
  change a.f (a.L (t • θ)) = _
  rw [map_smul,a.axis]
  exact hh

theorem formula (d : Launched g Φ x v e F) (hd : Module.finrank ℝ E = m+1)
    (hu : Module.finrank ℝ U = m+1) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → ∀ A : Mat m,
      variationJ g Φ x v e F s = s • A → ∀ b c : U,
        a.metric (s • θ) b c = inner ℝ b c +
          ((A *ᵥ projected a.u b) ⬝ᵥ (A *ᵥ projected a.u c) -
            projected a.u b ⬝ᵥ projected a.u c) := by
  have hr := d.regular.mono fun _ h => And.intro (h.1.of_le
    (show (1:WithTop ℕ∞) ≤ 3 by norm_num)) h.2
  have hθ : ‖θ‖ = 1 := by simpa only [Fin.cons_zero] using a.axes.1 0
  filter_upwards [a.germ.pull (L:=a.L.toContinuousLinearMap) hr hθ a.axis,
    d.polar_metric (L:=a.L.toContinuousLinearMap) hd hu a.axes a.axis a.side] with t hh hp
  intro ht A hA b c
  exact (hh ht b c).trans ((hp ht).2 A hA b c)

end NormalData
end BoundaryArea.LC
