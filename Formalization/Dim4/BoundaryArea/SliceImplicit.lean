import BoundaryArea.SliceLevels

/-! 由正横截角构造局部光滑半径，并验证在浅层上的最近点连续性。 -/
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
local instance comparisonTwoY5 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

include h in
theorem interior_germ {s : ℝ} (hs : s ∈ Ioo 0 ℓ₀) {x : M}
    (hx : (A₀).F (s • (u:Space 4)) ∈ (extChartAt I4 x).source) :
    ContinuousAt (A₀).F (s • (u:Space 4)) ∧
    ContDiffAt ℝ 1 (extChartAt I4 x ∘ (A₀).F) (s • (u:Space 4)) := by
  let z := s • (u:Space 4)
  have ho : (A₀).toFlow.D ∈ 𝓝 z := domain_open hc c p u h hs
  have hz := mem_of_mem_nhds ho
  have ha : ContinuousAt (A₀).F z :=
    ((A₀).cont z hz.1).continuousAt (mem_of_superset ho inter_subset_left)
  refine ⟨ha,?_⟩
  obtain ⟨q,_,B,_,_,hd,hh⟩ := (polarAt_full hc c p).metric z hz
  rw [nhdsWithin_eq_nhds.mpr ho] at hh
  have hq := hh.self_of_nhds.1.1
  have hb := hh.self_of_nhds.1.2.1
  have hi : (A₀).F z ∈ (I4).interior M := (J₀).inside hs
  have hn := mem_interior_iff_mem_nhds.mp (interior_chart hq hi)
  let T := extChartAt I4 x ∘ (extChartAt I4 q).symm
  have ht : ContDiffAt ℝ 1 T (B z) := by
    rw [← hb]
    exact ((change_smooth hq hx).contDiffAt hn).of_le (by norm_num)
  apply (ht.comp z hd).congr_of_eventuallyEq
  filter_upwards [hh] with y hy
  simp only [T,Function.comp_apply,← hy.1.2.1,(extChartAt I4 q).left_inv hy.1.1]

theorem derivative_back {s : ℝ} (hs : s ∈ Ioo 0 ℓ₀)
    (hd : DifferentiableAt ℝ (depthM ∘ (A₀).F) (s • (u:Space 4))) :
    depthRate (Γ₀) ℓ₀ (ℓ₀-s) = -fderiv ℝ (depthM ∘ (A₀).F) (s • (u:Space 4)) (u:Space 4) := by
  have he : HasDerivAt (fun t : ℝ => (ℓ₀-t) • (u:Space 4)) (-(u:Space 4)) (ℓ₀-s) := by
    simpa using (((hasDerivAt_id' (ℓ₀-s)).const_sub ℓ₀).smul_const (u:Space 4))
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ he
    (by simp : s • (u:Space 4) = (ℓ₀-(ℓ₀-s)) • (u:Space 4))
  rw [map_neg] at hh
  exact hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hs.1.trans hs.2) _
    ⟨(sub_pos.mpr hs.2).le,sub_le_self _ hs.1.le⟩)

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
local instance comparisonTwoY6 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

theorem smooth_depth (hu : u ∈ R₀) :
    ContDiffAt ℝ 1 (depthM ∘ (A₀).F) (d.radius u • (u:Space 4)) := by
  obtain ⟨z,b,_,hp⟩ := d.local_patch u hu
  obtain ⟨ht,hg⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  have hd := hp.smooth.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have he : depthM ∘ (A₀).F =ᶠ[𝓝 (d.radius u • (u:Space 4))]
      b.d.depth ∘ (extChartAt I4 (z:M) ∘ (A₀).F) := ht.eventually hp.depth
  exact (hd.comp _ (f:=extChartAt I4 (z:M) ∘ (A₀).F) hg).congr_of_eventuallyEq he

theorem slope_at (hu : u ∈ R₀) :
    fderiv ℝ (depthM ∘ (A₀).F) (d.radius u • (u:Space 4)) (u:Space 4) = -d.rate u := by
  have hh := derivative_back hc c p u (d.radius_mem u hu) ((d.smooth_depth u hu).differentiableAt le_rfl)
  have he : ℓ₀ - d.radius u = d.step u := sub_sub_cancel _ _
  rw [he] at hh
  unfold rate
  rw [hh,neg_neg]

theorem radial_implicit (hu : u ∈ R₀) :
    ∃ τ : Space 4 → ℝ, ContDiffAt ℝ 1 τ (u:Space 4) ∧ τ u = d.radius u ∧
      ∀ᶠ v : Dir in 𝓝 u, τ v = d.radius v := by
  let H := depthM ∘ (A₀).F
  let z := d.radius u • (u:Space 4)
  have hd : ContDiffAt ℝ 1 H z := d.smooth_depth u hu
  have he : H z = r := (d.step_spec u hu).target
  have ha : 0 < d.rate u := (d.step_spec u hu).pos
  have hh : fderiv ℝ H z (u:Space 4) < 0 := (d.slope_at u hu).trans_lt (neg_neg_of_pos ha)
  have hn : fderiv ℝ (fun y => H y - r) z (u:Space 4) ≠ 0 := by
    rw [((hd.differentiableAt le_rfl).hasFDerivAt.sub_const r).fderiv]
    exact hh.ne
  obtain ⟨τ,hτ,h₁,h₂,_⟩ := solve_last (l:=d.radius u) (u:=(u:Space 4))
    (hd.sub contDiffAt_const) (sub_eq_zero.mpr he) hn
  refine ⟨τ,hτ,h₁,?_⟩
  have hv : ContinuousAt (fun v : Dir => τ v) u :=
    hτ.continuousAt.comp continuous_subtype_val.continuousAt
  have hl := length_cont hc c p u hu.1
  have hw : ContinuousAt (fun v : Dir => τ v • (v:Space 4)) u :=
    hv.smul continuous_subtype_val.continuousAt
  have ht : Tendsto (fun v : Dir => τ v • (v:Space 4)) (𝓝 u) (𝓝 z) := by
    simpa only [h₁,z] using hw.tendsto
  have h₃ : ContinuousAt (fun v : Dir => fderiv ℝ H (τ v • (v:Space 4)) (v:Space 4)) u := by
    have ht' : ContinuousAt (fun v : Dir => fderiv ℝ H (τ v • (v:Space 4))) u := by
      have hj := (hd.fderiv_right (m:=0) (by norm_num)).continuousAt.tendsto.comp ht
      unfold ContinuousAt
      dsimp only
      rw [h₁]
      exact hj
    exact ht'.clm_apply continuous_subtype_val.continuousAt
  have hp : 0 < τ u := h₁.symm ▸ (d.radius_mem u hu).1
  have hq : τ u < ℓ₀ := h₁.symm ▸ (d.radius_mem u hu).2
  have hd' : ℓ₀ - τ u < d.δ := by rw [h₁,radius,sub_sub_cancel];exact (d.step_spec u hu).small
  have hg : fderiv ℝ H (τ u • (u:Space 4)) (u:Space 4) < 0 := by rw [h₁];exact hh
  filter_upwards [(selected_open hc c p K r).mem_nhds hu,hv.eventually (eventually_gt_nhds hp),
    (hl.sub hv).eventually (eventually_gt_nhds (sub_pos.mpr hq)),
    (hl.sub hv).eventually (eventually_lt_nhds hd'),h₃.eventually (eventually_lt_nhds hg),
    ht.eventually (hd.eventually (by simp)),continuous_subtype_val.continuousAt.eventually h₂]
    with v h hpos hlt hδ hs hdiff heq
  let L := 2*half (p,X₀ v)
  have hmem : τ v ∈ Ioo 0 L := ⟨hpos,sub_pos.mp hlt⟩
  have hV := derivative_back hc c p v hmem (hdiff.differentiableAt le_rfl)
  have hV' : 0 < depthRate (backChord hc c p v) L (L-τ v) := hV.symm ▸ neg_pos.mpr hs
  have hx : (depthM ∘ backChord hc c p v) (L-τ v) = r := by
    change H ((L-(L-τ v)) • (v:Space 4)) = r
    rw [sub_sub_cancel]
    exact sub_eq_zero.mp heq
  have hy := d.step_spec v h
  have hz := (d.profile v h.1).single (s:=L-τ v) ⟨hlt,sub_lt_self _ hpos⟩ hy.step hδ hy.small
    hV' hy.pos (hx.trans hy.target.symm)
  change τ v = L - d.step v
  rw [← hz,sub_sub_cancel]

end Level

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY7 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi


variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem foot_continuous (hc : (height4.boundaryForm M).lower 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y : M, footM y ∈ (I4).boundary M → depthM y = r → ContinuousAt footM y := by
  have h (p : (I4).boundary M) : ∀ᶠ y in 𝓝 (p:M), ContinuousAt footM y := by
    obtain ⟨b⟩ := wall_tube hc p
    obtain ⟨B,_,hb⟩ := b.patches hc (k:=1/2) (by constructor <;> norm_num)
    let φ := extChartAt I4 (p:M)
    filter_upwards [hb,eventually_eventually_nhds.mpr (b.identify hc),
      eventually_eventually_nhds.mpr hb] with y hy he hs
    have ht : ContinuousAt b.z y :=
      hy.smoothFoot.continuousAt.tendsto.comp (continuousAt_extChartAt' hy.src).tendsto
    have hm : ∀ᶠ q in 𝓝 y, b.z q ∈ φ.target := by
      filter_upwards [he,hs] with q hq hp
      rw [← hq.2.2.1]
      exact φ.map_source hp.foot_src
    have hf : ContinuousWithinAt φ.symm φ.target (b.z y) :=
      continuousOn_extChartAt_symm (p:M) (b.z y) hm.self_of_nhds
    have hu : Tendsto b.z (𝓝 y) (𝓝[φ.target] b.z y) := tendsto_nhdsWithin_iff.mpr ⟨ht.tendsto,hm⟩
    have ht' : ContinuousAt b.base y := hf.tendsto.comp hu
    exact ht'.congr_of_eventuallyEq (he.mono fun _ h' => h'.1)
  obtain ⟨δ,hδ,hw⟩ := uniform_collar (P:=fun (_ : Unit) y => ContinuousAt footM y)
    (fun q : (I4).boundary M => ⟨(),h q⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  intro y hy he
  obtain ⟨_,hu⟩ := hw _ hy
  exact hu y (by rw [mem_ball,dist_comm];exact he.trans_lt hr)

end BoundaryArea.Four
end
