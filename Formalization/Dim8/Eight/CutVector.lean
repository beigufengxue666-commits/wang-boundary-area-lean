import Eight.Rho
import Eight.Face
import Eight.ChartFlux
import Eight.LocalFormula

/-! 截断向量场在坐标图边缘的延零及正则性。 -/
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
local instance cutVecTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {a : M → ℝ} {X : E → E}

def localized (p : M) (g : E → Form E) (X : E → E) (a : M → ℝ) : E → E :=
  (φ p).target.indicator (fun z => rep a p z • volumeDensity coord g z • X z)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem localized_on {z} (hz : z ∈ (φ p).target) :
    localized p g X a =ᶠ[𝓝[S] z] (fun t => rep a p t • volumeDensity coord g t • X t) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I:=I8) hz] with t ht
  exact indicator_of_mem ht _

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem localized_support [CompactSpace M] (hs : tsupport a ⊆ (φ p).source) :
    IsCompact (φ p '' tsupport a) ∧ tsupport (localized p g X a) ⊆ φ p '' tsupport a := by
  have hk := (isClosed_tsupport a).isCompact.image_of_continuousOn (f:=φ p)
    (fun _ hy => (continuousAt_extChartAt' (hs hy)).continuousWithinAt)
  refine ⟨hk,closure_minimal ?_ hk.isClosed⟩
  intro z hz
  change localized p g X a z ≠ 0 at hz
  by_cases ht : z ∈ (φ p).target
  · refine ⟨(φ p).symm z,?_,(φ p).right_inv ht⟩
    by_contra hn
    exact hz (by simp only [localized,indicator_of_mem ht,rep,Function.comp_apply,image_eq_zero_of_notMem_tsupport hn,zero_smul])
  exact (hz (indicator_of_notMem ht _)).elim

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem gram_at (h : Covers u p x g f) :
    0 < (gram coord (g (φ p x))).det := by
  rw [h.metric (show φ p x ∈ S from mem_range_self _)]
  exact gram_positive h.source

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem localized_regular [CompactSpace M] (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    (hX : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 X (φ p x)) :
    ContDiffOn ℝ 1 (localized p g X a) S ∧ HasCompactSupport (localized p g X a) := by
  have ht : tsupport a ⊆ (φ p).source := fun _ hy => (hs _ hy).source
  obtain ⟨hk,hsub⟩ := localized_support (g:=g) (X:=X) ht
  refine ⟨?_,hk.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  intro z hz
  by_cases hn : z ∈ tsupport (localized p g X a)
  · obtain ⟨x,hx,rfl⟩ := hsub hn
    have h := hs x hx
    have hρ := density_regular coord (h.atPoint.smooth.of_le (by norm_num)) (gram_at h)
    have hv := ((rep_regular ha h.source).of_le (m:=1) (by norm_num)).smul
      (hρ.smul (hX x hx)).contDiffWithinAt
    have he := localized_on (g:=g) (X:=X) (a:=a) ((φ p).map_source h.source)
    exact hv.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hz)
  exact (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hn) |>.contDiffWithinAt

end Body


end BoundaryArea.Eight
end