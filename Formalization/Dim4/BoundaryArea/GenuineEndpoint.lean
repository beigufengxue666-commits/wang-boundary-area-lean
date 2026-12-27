import BoundaryArea.BeamCompare

/-! 从极点的微分恢复整条开弦的变分公式，接入真实出口和四维面积比较。 -/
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
local instance comparisonTwoX1 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (L : Space 4 ≃L[ℝ] Space 4)
theorem start_rate {B : Space 4 → Space 4}
    (hs : Seed I4 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0)
    (hi : ∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (a : Space 4) :
    (J₀).combinedRate (p:M) (inner ℝ a (u:Space 4)) (initialCoord hc c p u h L a) 0 =
      L a := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I4 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I4 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  let d := J₀
  let C := firstAxes hc c p u h
  let v := startVector p L a
  have ho := first_orth hc c p u h
  have he : ∑ i : Fin 4, inner ℝ v (C i) • C i = v := by
    apply frame_ext ho (Height.tangent_dim I4 (p:M))
    intro j
    rw [sum_inner]
    simp [C,real_inner_smul_left,orthonormal_iff_ite.mp ho]
  have ha : inner ℝ v (C 0) = inner ℝ a (u:Space 4) := by rw [show C 0 = _ from hr,hv]
  have hw (i : Fin 4) : coframe I4 (p:M) (C i) =
      alongChart I4 (fun s : ℝ => (A₀).F (s • (u:Space 4))) (p:M) (d.vec i) 0 :=
    atPoint_components (γ:=fun s : ℝ => (A₀).F (s • (u:Space 4))) (t:=0) (at_origin hc c p u) (d.vec i)
  have hc' := congrArg (coframe I4 (p:M)) he
  rw [Fin.sum_univ_succ,ha,map_add,map_smul,hw,map_sum] at hc'
  simp only [map_smul,hw] at hc'
  have he' : coframe I4 (p:M) v = L a := (coframe I4 (p:M)).apply_symm_apply _
  rw [he'] at hc'
  unfold ChordJacobi.combinedRate
  simp only [alongChart,((J₀).initial (initialCoord hc c p u h L a)).2,ChordFrame.lift,map_sum,map_smul]
  exact hc'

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
local instance comparisonTwoX2 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 开弦角向微分无需附加任何变分假设。 -/
theorem genuine_beam : BeamLaw hc c p u h := by
  intro B L hs hd hi s ht q hq a
  let F := (A₀).toFlow
  let d : ChordJacobi (beam F (u:Space 4)) ℓ₀ := J₀
  let w := initialCoord hc c p u h L a
  let b := inner ℝ a (u:Space 4)
  have hn : (u:Space 4) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hz : ℓ₀ • (u:Space 4) ∈ F.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  have ho : ∀ t ∈ Ioo 0 ℓ₀, F.D ∈ 𝓝 (t • (u:Space 4)) :=
    fun _ h' => domain_open hc c p u h h'
  have hf : ∀ t ∈ Ioo 0 ℓ₀, DifferentiableAt ℝ
      (extChartAt I4 (beam F (u:Space 4) t) ∘ F.F) (t • (u:Space 4)) := by
    intro t hu
    obtain ⟨hm,hy⟩ := beam_inside (A:=A₀) (θ:=u) (wall_short hc) d.length hz hu
    exact ((polarAt_full hc c p).center hm hy).1.hasFDerivAt.differentiableAt
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), d.agreesAt a b w t :=
    d.first_equal a b w hs (wall_short hc) hn ho hf hd (start_rate hc c p u h L hs hd hi a)
  have hA : ∀ t ∈ Ioo 0 ℓ₀, d.agreesAt a b w t :=
    interval_forward h₀ (fun _ ht' => d.along_equal a b w hs (wall_short hc) hn ho hf ht')
  exact hA s ht q hq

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
local instance comparisonTwoX3 : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 在正则射线上两条等式同时成立。D 使用实际出口微分，时间以弧长标定。 -/
theorem endpoint_identities :
    let D := projectedD hc c p u h (polarAt_origin hc c p)
    let T := transverse (finalAxes hc c p u h) (terminalBasis (X₀ u))
    T * D = (J₀).v.J ℓ₀ ∧ |D.det| = |(D₀ p u).det| :=
  ⟨true_projection hc c p u h (genuine_beam hc c p u h),true_volume hc c p u h⟩

def geometricLink : EndpointLink hc c p u h :=
  actualLinks hc c p (genuine_beam hc c p) u h

theorem flat_pull : FlatPull hc c p :=
  recovers_flat hc c p (fun v hv => of_beam hc c p v hv (genuine_beam hc c p v hv))
    (polarAt_origin hc c p)

end ExitCoordinates

def geometricDivergence := exitDivergence hc c p (ExitCoordinates.geometricLink hc c p)

variable [MeasurableSpace M] [BorelSpace M]

theorem area_from_approximation4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (a : ∀ q, ∃ K > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Nonempty (Weak.Family q K δ (geometricDivergence hc c q))) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_index4 hc c hr (ExitCoordinates.geometricLink hc c) (ExitCoordinates.flat_pull hc c)
    (fun q hq => ⟨hq,a q⟩)

theorem area_bound_from_approximation4 (hr : RicciSign I4 M)
    (a : ∃ K > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Nonempty (Weak.Family p K δ (geometricDivergence hc c p))) :
    (μH[(3:ℝ)] ((I4).boundary M)).toReal ≤
      (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
  area_bound_from_index4 hc c p hr (ExitCoordinates.geometricLink hc c p)
    ⟨⟨(naturalCoordinates hc c).dst p,(naturalCoordinates hc c).target_orth p⟩,a⟩

end BoundaryArea.Four
end
