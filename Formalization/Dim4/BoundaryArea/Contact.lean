import BoundaryArea.RadialChain
import BoundaryArea.MetricSplit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! 用单侧二阶导数检验最短线是否可在中途接触边界。 -/
noncomputable section
open Set Manifold Bundle Filter Topology
open scoped Manifold
namespace BoundaryArea.Intrinsic
open Rigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I in
theorem minimizing [CompactSpace M] : Segments (univ : Set M) :=
  Divisible.segments (split I)

theorem minimum_second {f : ℝ → ℝ} {t q : ℝ} (h : IsLocalMin f t)
    (hf : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u)
    (hd : HasDerivAt (deriv f) q t) : 0 ≤ q := by
  by_contra! hn
  have h₀ := h.deriv_eq_zero
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)
  have hneg : ∀ᶠ u in 𝓝[>] t, deriv f u < 0 := by
    filter_upwards [hs.eventually (gt_mem_nhds hn), self_mem_nhdsWithin] with u hu hut
    change slope (deriv f) t u < 0 at hu
    rw [slope_def_field,h₀,sub_zero,div_lt_iff₀ (sub_pos.mpr hut),zero_mul] at hu
    exact hu
  have hmin : ∀ᶠ u in 𝓝 t, f t ≤ f u := h
  have hh := hneg.and ((hf.and hmin).filter_mono (nhdsWithin_le_nhds (s := Ioi t)))
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  have hdiff : DifferentiableOn ℝ f (Icc t b) := by
    intro v hv
    rcases hv.1.eq_or_lt with he|he
    · subst v
      exact hf.self_of_nhds.differentiableWithinAt
    · exact (hsub (show v ∈ Ioc t b from ⟨he,hv.2⟩)).2.1.differentiableWithinAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hb hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  exact (hsub (Ioo_subset_Ioc_self hu)).1.not_ge ((div_nonneg
    (sub_nonneg.mpr (hsub (right_mem_Ioc.mpr hb)).2.2) (sub_nonneg.mpr hb.le)).trans_eq he.symm)

end BoundaryArea.Intrinsic
