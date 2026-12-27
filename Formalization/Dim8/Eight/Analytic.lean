import Eight.Final
import Eight.RangeSpace
import Eight.ChartFlux

/-! 将面积证明需要的分析命题写在归一化度量上。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance analyticTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem ExitCoordinates
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)]

def WeakProblem (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ μ : Measure M, (∀ᵐ y ∂μ, y ∈ (I8).interior M) ∧ CurrentParts hc μ ∧
    ∀ f : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) ∞ f → SmallLap hc μ f

def DensityProblem (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (μ : Measure M) (hin : ∀ᵐ y ∂μ, y ∈ (I8).interior M),
    IsFiniteMeasure μ ∧ ByParts hc μ ∧
    OnlyConstants (Problem.image hc hin)

theorem weak_spectrum (hc : (height8.boundaryForm M).lower 1)
    (hr : RicciSign I8 M) (h : WeakProblem hc) : wallSpectrum M := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hin,hs,ha⟩ := h
  intro p
  have hp := spectrum_of_small_lap hc hr hin hs ha p
  unfold measuredCos at hp
  rw [show depthM (M:=M) = fun y => infDist y ((I8).boundary M) from funext depthM_eq_inf] at hp
  exact hp

theorem dense_spectrum (hc : (height8.boundaryForm M).lower 1)
    (hr : RicciSign I8 M) (h : DensityProblem hc) : wallSpectrum M := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  haveI : CompactSpace ((I8).boundary M) := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  let ν := surface ((I8).boundary M)
  by_cases hz : ν = 0
  · intro p
    refine ⟨0,?_,?_⟩ <;> simp only [show surface ((I8).boundary M) = 0 from hz,
      integrable_zero_measure,integral_zero_measure,le_refl]
  have hne : ν.real univ ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hz).ne' (measure_ne_top _ _)).ne'
  obtain ⟨μ,hin,hμ,hs,hK⟩ := h
  haveI : IsFiniteMeasure μ := hμ
  apply weak_spectrum hc hr
  refine ⟨μ,hin,fun u => (hs u).1,?_⟩
  intro f hf
  have hi : Integrable (fun x : (I8).boundary M => f (x:M)) ν :=
    (hf.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact of_density hc hs hne hi (approximate_of_image hc hin (fun u _ => lap_mem hc hin u) hK hf)

variable {k : ℝ}

def scaledProblem (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    (hk : 0 < k) : Prop :=
  let hs := Rescale.smooth (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  ∀ hc : (height8.boundaryForm M).lower 1, DensityProblem hc

theorem spectrum_of_problem (hk : 0 < k) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) (h : scaledProblem M hk) : scaledSpectrum M hk := by
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  have h₁ := Rescale.ricci hk hr
  have h₂ := Rescale.lower hk (Rescale.wall_iff.mpr hc)
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact dense_spectrum (Rescale.wall_iff.mp h₂) h₁ (h _)

end BoundaryArea.Eight
end
