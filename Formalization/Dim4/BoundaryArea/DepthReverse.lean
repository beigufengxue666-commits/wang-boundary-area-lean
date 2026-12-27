import BoundaryArea.DepthUniform

/-! 用反向极坐标的起点微分识别出口余弦。 -/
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
local instance comparisonTwoU12 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def backChord (s : ℝ) := (A₀).F ((ℓ₀-s) • (u:Space 4))

local notation "Γ₀" => backChord hc c p u

include h in
theorem back_data : UnitSegment (Γ₀) ℓ₀ ∧ MapsTo (Γ₀) (Ioo 0 ℓ₀) ((I4).interior M) ∧
    (Γ₀) 0 = (X₀ u:M) := by
  refine ⟨(J₀).unit.backwards le_rfl le_rfl,?_,?_⟩
  · intro t ht
    exact (J₀).inside ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  · rw [backChord,sub_zero]
    exact at_exit hc c p u h

include h in
theorem back_start : depthM ((Γ₀) 0) = 0 ∧
    depthRate (Γ₀) ℓ₀ 0 = b₀ (p,X₀ u) := by
  let x := X₀ u
  let l := ℓ₀
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  let φ := extChartAt I4 (x:M)
  let S := Icc 0 l
  obtain ⟨B,L,hs,hd,_,ha⟩ := polarAt_origin hc c x
  obtain ⟨hv,he⟩ := reversed_path hc c p u h
  obtain ⟨hu,_,h₀⟩ := back_data hc c p u h
  have hl : 0 < l := (J₀).length
  have hz : l • (v:Space 4) ∈ Q.toFlow.D := by
    have hh := hv.2.1
    rw [show dist (x:M) (p:M) = l by unfold l;rw [Shot.length_eq];exact dist_comm _ _] at hh
    exact hh
  have h₁ := initial_chart (A:=Q) (θ:=v) hs hd hl hz
  have h₂ : HasDerivWithinAt (φ ∘ (Γ₀)) (L v) S 0 := by
    apply h₁.congr
    · intro t ht
      have ht' : l-t ∈ Icc 0 l := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
      have hp := he (l-t) ht'
      change (A₀).F ((l-t) • (u:Space 4)) = Q.F ((l-(l-t)) • (v:Space 4)) at hp
      rw [sub_sub_cancel] at hp
      exact congrArg φ hp
    · rw [Function.comp_apply,h₀,zero_smul,Q.origin]
  obtain ⟨b⟩ := wall_tube hc x
  have hi : depthM =ᶠ[𝓝 (x:M)] b.r := (b.identify hc).mono fun _ hh => hh.2.2.2
  have hh : (Γ₀) 0 = (x:M) := h₀
  have hy : depthM ((Γ₀) 0) = 0 := by rw [hh,hi.eq_of_nhds,b.center_zero]
  refine ⟨hy,?_⟩
  have ht : Tendsto (Γ₀) (𝓝[S] 0) (𝓝 (x:M)) := by
    rw [← hh]
    exact hu.cont _ (left_mem_Icc.mpr hl.le)
  have hq : (φ ∘ (Γ₀)) 0 = φ (x:M) := congrArg φ hh
  have hg : DifferentiableAt ℝ b.d.depth ((φ ∘ (Γ₀)) 0) :=
    hq.symm ▸ b.d.depth_smooth.differentiableAt (by norm_num)
  have hu' := (hg.hasFDerivAt.comp_hasDerivWithinAt _ h₂).congr_of_eventuallyEq
    (ht.eventually hi) (show depthM ((Γ₀) 0) = b.r ((Γ₀) 0) by rw [hh,hi.eq_of_nhds])
  change derivWithin (fun x => depthM ((Γ₀) x)) S 0 = inner ℝ (v:Space 4) (c:Space 4)
  rw [hu'.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)),hq]
  unfold φ
  rw [b.d.wall_pair,span_raw b.ext,ha]

end ExitCoordinates
end BoundaryArea.Four
end
