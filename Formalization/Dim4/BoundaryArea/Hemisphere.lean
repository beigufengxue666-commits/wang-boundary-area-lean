import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # 球面测度、赤道零测与方向半球 -/
noncomputable section
open MeasureTheory Metric Set
open scoped Pointwise ENNReal
namespace BoundaryArea.Angle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (l : E →L[ℝ] ℝ)

abbrev UnitDir (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

def hemi : Set (UnitDir E) := {x | 0 < l x}
def equator : Set (UnitDir E) := {x | l x = 0}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma hemi_open : IsOpen (hemi l) :=
  isOpen_lt continuous_const (l.continuous.comp continuous_subtype_val)

theorem equator_null (hl : l ≠ 0) : ν.toSphere (equator l) = 0 := by
  have he : MeasurableSet (equator l) :=
    (isClosed_eq (l.continuous.comp continuous_subtype_val) continuous_const).measurableSet
  have hk : LinearMap.ker l.toLinearMap ≠ ⊤ := by
    intro h
    have h0 := LinearMap.ker_eq_top.mp h
    exact hl (by ext x; exact DFunLike.congr_fun h0 x)
  have hs : Ioo (0 : ℝ) 1 • ((↑) '' equator l : Set E) ⊆ LinearMap.ker l.toLinearMap := by
    rintro x ⟨r, _, _, ⟨v, hv, rfl⟩, rfl⟩
    change l (r • (v : E)) = 0
    rw [map_smul, show l (v : E) = 0 from hv, smul_zero]
  rw [ν.toSphere_apply' he, measure_mono_null hs (Measure.addHaar_submodule ν _ hk), mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma reflected_cone :
    Ioo (0 : ℝ) 1 • ((↑) '' hemi (-l) : Set E) =
      -(Ioo (0 : ℝ) 1 • ((↑) '' hemi l : Set E)) := by
  ext x
  rw [Set.mem_neg]
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    have hm : -(v : E) ∈ sphere (0 : E) 1 := by simp
    refine ⟨r, hr, _, ⟨⟨-(v : E), hm⟩, ?_, rfl⟩, smul_neg r (v : E)⟩
    change 0 < l (-(v : E))
    rw [map_neg]
    exact hv
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, h⟩
    have hm : -(v : E) ∈ sphere (0 : E) 1 := by simp
    refine ⟨r, hr, _, ⟨⟨-(v : E), hm⟩, ?_, rfl⟩, ?_⟩
    · change 0 < -l (-(v : E))
      rw [map_neg, neg_neg]
      exact hv
    · change r • (v : E) = -x at h
      change r • (-(v : E)) = x
      rw [smul_neg, h, neg_neg]

theorem hemi_neg : ν.toSphere (hemi (-l)) = ν.toSphere (hemi l) := by
  rw [ν.toSphere_apply' (hemi_open _).measurableSet, reflected_cone, Measure.measure_neg,
    ν.toSphere_apply' (hemi_open _).measurableSet]

theorem hemi_half (hl : l ≠ 0) :
    2 * (ν.toSphere.restrict (hemi l)).real univ = ν.toSphere.real univ := by
  have hne : ∀ᵐ x ∂ν.toSphere, x ∉ equator l := by
    rw [ae_iff]
    simpa using equator_null ν l hl
  have he : (hemi l)ᶜ =ᵐ[ν.toSphere] hemi (-l) := by
    filter_upwards [hne] with x hx
    change (¬ 0 < l x) = (0 < -l x)
    change l x ≠ 0 at hx
    exact propext ⟨fun h => neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hx),
      fun h => not_lt.mpr (neg_pos.mp h).le⟩
  have h := measureReal_compl (μ := ν.toSphere) (hemi_open l).measurableSet
  rw [measureReal_congr he] at h
  simp only [Measure.real_def, hemi_neg ν l] at h
  rw [Measure.real_def, Measure.restrict_apply_univ, Measure.real_def]
  linarith

end BoundaryArea.Angle
