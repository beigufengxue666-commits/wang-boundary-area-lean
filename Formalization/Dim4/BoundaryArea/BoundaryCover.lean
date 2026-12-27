import BoundaryArea.StandardFour
import BoundaryArea.ChartLipschitz
import BoundaryArea.InteriorChart
import BoundaryArea.Wall

/-! 从光滑黎曼度量、标准半空间模型和紧致性构造有限个有界 Lipschitz 边界片。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Metric Manifold Bundle
open scoped NNReal Manifold
namespace BoundaryArea.Four
open Intrinsic Rigidity
local notation "H4" => EuclideanHalfSpace 4
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace H4 M] [IsManifold I4 1 M]

theorem wall_chart {p x : M} (hp : x ∈ (extChartAt I4 p).source) :
    x ∈ (I4).boundary M ↔ extChartAt I4 p x 0 = 0 := by
  have hr : extChartAt I4 p x ∈ range I4 := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have h₀ : 0 ≤ extChartAt I4 p x 0 := hr
  rw [← ModelWithCorners.compl_interior,mem_compl_iff]
  have he : x ∈ (I4).interior M ↔ extChartAt I4 p x ∈ interior (range I4) :=
    ⟨interior_chart hp,chart_interior hp⟩
  rw [he,interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬0 < extChartAt I4 p x 0 ↔ _
  exact ⟨fun h => le_antisymm (not_lt.mp h) h₀,fun h => by rw [h]; exact lt_irrefl _⟩

variable [RiemannianBundle (fun x : M => TangentSpace I4 x)]
    [IsRiemannianManifold I4 M]
    [hsmooth : IsContMDiffRiemannianBundle I4 2 (Space 4) (fun x : M => TangentSpace I4 x)]

theorem boundary_patch (p : (I4).boundary M) :
    ∃ (U : Set (Space 3)) (j : Space 3 → (I4).boundary M) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ Bornology.IsBounded U ∧ j '' U ∈ 𝓝 p := by
  classical
  haveI : IsContinuousRiemannianBundle (Space 4) (fun x : M => TangentSpace I4 x) := by
    obtain ⟨g,hg,hi⟩ := hsmooth.exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  let φ := extChartAt I4 (p:M)
  obtain ⟨r,hr,K,ht,hK⟩ := chart_lipschitz I4 (p:M)
  let q := projectWall (φ (p:M))
  let U := wall ⁻¹' ball (φ (p:M)) r ∩ ball q 1
  have ho : IsOpen U := (isOpen_ball.preimage wall.continuous).inter isOpen_ball
  have hb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have hz : φ (p:M) 0 = 0 := (wall_chart (mem_extChartAt_source (p:M))).mp p.property
  have hq : q ∈ U := by
    refine ⟨?_,mem_ball_self one_pos⟩
    change wall (projectWall (φ (p:M))) ∈ ball (φ (p:M)) r
    rw [wall_project hz]
    exact mem_ball_self hr
  have hU {u : Space 3} (hu : u ∈ U) :
      wall u ∈ ball (φ (p:M)) r ∩ range I4 := ⟨hu.1,wall_range u⟩
  have hbd (u : Space 3) (hu : u ∈ U) : φ.symm (wall u) ∈ (I4).boundary M := by
    have h₀ : wall u ∈ φ.target := ht (hU hu)
    apply (wall_chart (φ.map_target h₀)).mpr
    change φ (φ.symm (wall u)) 0 = 0
    rw [φ.right_inv h₀,wall_zero]
  let j : Space 3 → (I4).boundary M := fun u =>
    if hu : u ∈ U then ⟨φ.symm (wall u),hbd u hu⟩ else p
  have hj {u : Space 3} (hu : u ∈ U) : (j u:M) = φ.symm (wall u) := by
    simp only [j,dif_pos hu]
  refine ⟨U,j,K * ‖wall‖₊,?_,ho,hb,?_⟩
  · intro u hu v hv
    change edist (j u:M) (j v:M) ≤ _
    rw [hj hu,hj hv,ENNReal.coe_mul, mul_assoc]
    exact (hK (hU hu) (hU hv)).trans (mul_le_mul_of_nonneg_left (wall.lipschitz u v) (by positivity))
  · have hφ : ContinuousAt (fun x : (I4).boundary M => φ (x:M)) p :=
      (continuousAt_extChartAt (I:=I4) (p:M)).comp continuous_subtype_val.continuousAt
    have hproj : ContinuousAt (fun x : (I4).boundary M => projectWall (φ (x:M))) p :=
      projectWall.continuous.continuousAt.comp hφ
    have hn : ∀ᶠ x : (I4).boundary M in 𝓝 p, (x:M) ∈ φ.source :=
      continuous_subtype_val.continuousAt.eventually
        (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I4) (p:M)))
    filter_upwards [hn,hproj.preimage_mem_nhds (ho.mem_nhds hq)] with x hx hy
    refine ⟨_,hy,Subtype.ext ?_⟩
    have he : φ (x:M) 0 = 0 := (wall_chart hx).mp x.property
    rw [hj hy,wall_project he,φ.left_inv hx]

variable (M) [CompactSpace M]
theorem boundary_cover :
    ∃ n : ℕ, Nonempty (Parametrization ((I4).boundary M) 3 (Fin n)) := by
  haveI : CompactSpace ((I4).boundary M) := by
    have hc : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact finite_patches boundary_patch

def finiteCharts :
    Parametrization ((I4).boundary M) 3 (Fin (boundary_cover M).choose) :=
  Classical.choice (boundary_cover M).choose_spec

variable {M} [MeasurableSpace M] [BorelSpace M] [Nonempty ((I4).boundary M)]
    {P : Type*} [TopologicalSpace P] [T2Space P] {c : Dir}
    {b : (I4).boundary M × (I4).boundary M → ℝ}

open Rigidity in
theorem covered4 (hr : RicciSign I4 M) (hc : (height4.boundaryForm M).lower 1)
    (he : ∀ p, ∃ ρ : Defining (height4.boundaryForm M) p, ρ.Extension)
    (s : ∀ p, MetricPaths P c (finiteCharts M) (height4.boundaryForm M).matrix b p)
    (a : ∀ p, LocalConstruction (s p).paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  standard4 hr hc he s a

end BoundaryArea.Four
