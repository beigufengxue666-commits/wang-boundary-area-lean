import BoundaryArea.SliceMeasure

/-! 截面比较的四维面积与等号刚性入口。 -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

variable {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}


def IndexCover.admissible (s : IndexCover c b p) : Prop :=
  ∀ u, (s.D u).det ≠ 0 → 0 < 2*half (p,s.X u) ∧
    0 < b (p,s.X u) ∧ b (p,s.X u) ≤ 1 ∧ s.J u ≤ (2*half (p,s.X u))^3

def IndexCover.hasSlices (s : IndexCover c b p) : Prop :=
  Collar.Slices (directions 3 c) (fun u => |(s.D u).det|)
    (fun u => 2*half (p,s.X u)) (fun u => b (p,s.X u))

theorem IndexCover.by_slices (s : IndexCover c b p)
    [IsFiniteMeasure (surface (I.boundary M))]
    (h : s.admissible) (a : s.hasSlices) :
    (surface (I.boundary M)).real univ ≤ 2 * (directions 3 c).real univ ∧
    ((surface (I.boundary M)).real univ = 2 * (directions 3 c).real univ →
      (∀ᵐ x ∂surface (I.boundary M), half (p,x) = b (p,x)) ∧
      ∀ᵐ u ∂directions 3 c, (s.D u).det ≠ 0 ∧ s.J u = (2*half (p,s.X u))^3) := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : Nonempty Dir := ⟨c⟩
  have hf : surface (I.boundary M) =
      Measure.map s.X ((directions 3 c).withDensity (jacWeight s.D)) :=
    s.localMap.formula (m:=3) (by simp [Space]) (facing_open c).measurableSet s.inward s.full
  obtain ⟨hi,he⟩ := Collar.total_mass s.localMap.mx s.localMap.mw (fun _ => abs_nonneg _) hf
  obtain ⟨h₁,h₂⟩ := Collar.Slices.estimate a s.localMap.mw hi (fun _ => abs_nonneg _)
    (fun u hu => h u (abs_pos.mp hu))
  rw [he] at h₁ h₂
  refine ⟨h₁,fun heq => ⟨?_,?_⟩⟩
  · filter_upwards [Collar.transfer s.localMap hf s.full (h₂ heq)] with x hx
    obtain ⟨u,_,rfl,_,hu,_⟩ := hx
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hu
  · filter_upwards [h₂ heq] with u hu
    exact ⟨abs_pos.mp hu.1,hu.2.2⟩

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

variable {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem slice_pole [IsFiniteMeasure (surface (I.boundary M))]
    (hs : ShortCharts (I.interior M))
    (s : ∀ p, IndexCover c b p)
    (hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices)
    (he : (surface (I.boundary M)).real univ = 2 * (directions 3 c).real univ) :
    Round (I.interior M) (c:Space 4) := by
  haveI := dim_four
  haveI : NeZero (surface (I.boundary M)) := ⟨by
    intro h₀
    have hp := angle_positive c
    rw [← he,h₀] at hp
    simp at hp⟩
  have hh := fun p => ((s p).by_slices (h p) (a p)).2 he
  obtain ⟨p,_,T,hd,ht⟩ := dense_angle (μ:=surface (I.boundary M)) (b:=b) hg fun p _ => (hh p).1
  let f := (s p).flow.fan hs (Angle.unit c)
  apply f.round _ ((s p).flow.charts hs (Angle.unit c))
  apply f.all_good (fun u : Dir => (u:Space 4)) (dir_support (m:=3) c)
  filter_upwards [(hh p).2] with u hu
  exact (s p).rigid u hu.1 ((s p).extend_angle hd ht u hu.1) hu.2 hs

theorem slice_area4 {ι : Type*} [Countable ι]
    (e : Parametrization (I.boundary M) 3 ι) [Nonempty (I.boundary M)] (hs : ShortCharts (I.interior M))

    (s : ∀ p, IndexCover c b p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices) :
    let A := (μH[(3:ℝ)] (I.boundary M)).toReal
    let areaSphere := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 4) 1) := by
  haveI := dim_four
  haveI := dir_finite (m:=3) c
  haveI : CompactSpace (I.boundary M) := by
    have h : IsClosed (I.boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := e.finite
  let z := Classical.choice (inferInstance : Nonempty (I.boundary M))
  have hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p := by
    filter_upwards [(s z).full] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact (s z).at_endpoint u hu
  have hp := ((s z).by_slices (h z) (a z)).1
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have hareaSphere : 2*(directions 3 c).real univ = (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
    by simpa using half_area (m:=3) c
  have hi : Round (I.interior M) (c:Space 4) ↔ RoundAt (I.interior M) (0:Space 4) 1 := by
    simpa using round_scale (c := (c:Space 4)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.trans_eq hareaSphere),?_,?_⟩
  · intro he
    exact hi.mp (slice_pole hs s hg h a (ha.trans (he.trans hareaSphere.symm)))
  · intro h
    have he := (hi.mpr h).hausdorff 3
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he


end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance comparisonTwoP3 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

theorem density_inward (hr : RicciSign I4 M) :
    0 < ℓ₀ ∧ 0 < b₀ (p,X₀ u) ∧ b₀ (p,X₀ u) ≤ 1 ∧
    |(D₀ p u).det| * b₀ (p,X₀ u) ≤ ℓ₀^3 ∧
    ∀ s ∈ Ioo 0 ℓ₀, (s/ℓ₀)^3 * (|(D₀ p u).det| * b₀ (p,X₀ u)) ≤
      ((J₀).v.J s).det := by
  let w := geometricLink hc c p u h
  let d := radialSolution hc c p u h
  have ht : 0 < half (p,X₀ u) := pos_of_mul_pos_right d.length (by norm_num)
  have hx : p ≠ X₀ u := by
    intro hx
    have he : dist p (X₀ u) = 0 := dist_eq_zero.mpr hx
    change 0 < dist p (X₀ u)/2 at ht
    rw [he,zero_div] at ht
    exact (lt_irrefl _ ht)
  have hb := cosine_pos hc c D₀ hx
  have hd : w.D.det ≠ 0 := by
    apply abs_pos.mp
    rw [w.volume]
    exact abs_pos.mpr h
  have hk (s) (hs : s ∈ Ioo 0 (2*half (p,X₀ u))) : 0 ≤ (d.v.K s).trace := by
    rw [d.curvature]
    exact d.trace_nonneg hr (Ioo_subset_Icc_self hs)
  have hu : b₀ (p,X₀ u) ≤ 1 := by
    have h₀ : 0 ≤ w.e.V ⬝ᵥ w.e.V := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith only [h₀,w.e.unit]
  have hreg := d.v.regular (d.second hc) (w.e.blocks.regular hb hd)
  have hh := d.v.regular_exit ht hb hu (d.second hc) hk w.e.blocks hd
  let F := d.v.frame hreg
  have he : |w.D.det| * b₀ (p,X₀ u) = (d.v.J ℓ₀).det := (eq_div_iff hb.ne').mp hh.det
  rw [w.volume] at he
  have hJ (s : ℝ) : (d.v.J s).det = s^3 * F.density s := by
    rw [← F.jac_det]
    unfold F
    rw [d.v.original_jac]
  have hl := d.length
  refine ⟨hl,hb,hu,?_,?_⟩
  · rw [he,hJ]
    exact mul_le_of_le_one_right (pow_pos hl 3).le (F.density_le hk ⟨hl.le,le_rfl⟩)
  intro s hs
  change _ ≤ (d.v.J s).det
  rw [he,hJ,hJ]
  have h₁ := F.density_anti hk (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hl.le) hs.2.le
  rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_pos hl 3).ne']
  exact mul_le_mul_of_nonneg_left h₁ (pow_pos hs.1 3).le

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance comparisonTwoP4 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

end ExitCoordinates
open ExitCoordinates

def innerSlices : Prop :=
  Collar.Slices (directions 3 c) (fun u => |(D₀ p u).det|)
    (fun u => 2*half (p,X₀ u)) (fun u => b₀ (p,X₀ u))

variable [MeasurableSpace M] [BorelSpace M]

theorem area_from_slices4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (hs : ∀ q, innerSlices hc c q) :
    let A := (μH[(3:ℝ)] ((I4).boundary M)).toReal
    let areaSphere := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) := by
  apply slice_area4 (finiteCharts M) (wall_short hc)
    (fun q => comparisonCover hc c q (geometricLink hc c q) hr (flat_pull hc c q))
  · intro q v hv
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := density_inward hc c q v hv hr
    exact ⟨h₁,h₂,h₃,h₄⟩
  · exact hs

end BoundaryArea.Four
end
