import BoundaryArea.VariationDensity

/-! 沿任一有度量延拓的坐标片构造扰动能量并两次积分求导。 -/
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
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

structure Patch (γ : ℝ → M) (a b : ℝ) where
  p : M
  g : Space 4 → Form (Space 4)
  G : Space 4 → Form (Space 4)
  eq : EqOn g (metricIn I4 p) (range I4)
  smooth : ContDiff ℝ 2 G
  point : ∀ s ∈ Icc a b, γ s ∈ (extChartAt I4 p).source ∧
    MetricAt g (extChartAt I4 p (γ s)) ∧ G =ᶠ[𝓝 (extChartAt I4 p (γ s))] g

variable [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

theorem local_patch (d : ChordJacobi γ L) (ht : t ∈ Icc 0 L) :
    ∃ U ∈ 𝓝 t, ∀ l r : ℝ, Icc l r ⊆ U ∩ Icc 0 L → Nonempty (Patch γ l r) := by
  obtain ⟨g,he,hg,_⟩ := metric_germ_four (γ t)
  obtain ⟨G,hG,hq⟩ := smooth_patch hg
  let p := γ t
  let c := extChartAt I4 p ∘ γ
  have hc : ContinuousWithinAt c (Icc 0 L) t :=
    (continuousAt_extChartAt (I:=I4) (γ t)).comp_continuousWithinAt
      (d.unit.cont t ht)
  have h : ∀ᶠ s in 𝓝[Icc 0 L] t, γ s ∈ (extChartAt I4 p).source ∧
      MetricAt g (c s) ∧ G =ᶠ[𝓝 (c s)] g :=
    by
      filter_upwards [(d.unit.cont t ht).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I:=I4) p),
        hc.eventually (hg.eventually.and hq.eventuallyEq_nhds)] with s hs hs'
      exact ⟨hs,hs'⟩
  obtain ⟨U,hU,hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  exact ⟨U,hU,fun _ _ hsub => ⟨⟨p,g,G,he,hG,fun _ hs => hU' (hsub hs)⟩⟩⟩

end ChordJacobi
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

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance arcMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 3)

def coefficients (t : ℝ) : BendData (Space 4) :=
  bendData P.g (extChartAt I4 P.p (γ t)) (d.speed P.p t) (d.components P.p t (X.y t))
    (d.raw P.g P.p t (X.y t) (X.dy t))

theorem coefficients_cont (hc : (height4.boundaryForm M).lower 1) (ha : 0 ≤ a) (hb : b ≤ L) :
    ContinuousOn (d.coefficients P X) (Icc a b) := by
  intro s hs
  have ht := Icc_subset_Icc ha hb hs
  obtain ⟨hp,hg,_⟩ := P.point s hs
  have hv : ContinuousWithinAt (d.speed P.p) (Icc 0 L) s :=
    (d.parallel 0 s ht P.p hp).continuousWithinAt
  have hc' := (d.speed_rate hc ht hp).continuousWithinAt
  have hy := (d.raw_rate hc ht hp P.eq hg X).continuousWithinAt
  have hz : ContinuousWithinAt (fun t => d.components P.p t (X.dy t)) (Icc 0 L) s := by
    have he : (fun t => d.components P.p t (X.dy t)) =
        fun t => ∑ i : Fin 3, X.dy t i • alongChart I4 γ P.p (d.vec i.succ) t := by
      funext t
      simp only [components,alongChart,ChordFrame.lift,map_sum,map_smul]
    rw [he]
    apply tendsto_finset_sum
    intro i _
    exact
      ((continuous_apply i).comp X.cont).continuousWithinAt.smul
        (d.parallel i.succ s ht P.p hp).continuousWithinAt
  change MetricAt P.g ((extChartAt I4 P.p ∘ γ) s) at hg
  have hw := hz.sub (((hg.regular.continuousAt.comp_continuousWithinAt hc').clm_apply hv).clm_apply hy)
  exact (bendData_cont hg hc' hv hy hw).mono (Icc_subset_Icc ha hb)

end ChordJacobi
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

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance pieceMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 3)

def cost (r : ℝ) : ℝ :=
  ∫ s in a..b, actionValue P.G (r,d.coefficients P X s)

theorem cost_density (hc : (height4.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∃ D : Density, d.cost P X = D.energy a b ∧
      (∀ t ∈ Icc a b, D.value 0 t = 1) ∧
      ∀ t ∈ Icc a b, D.second 0 t = d.v.term X X t := by
  obtain ⟨D,hD⟩ := make_density (action_smooth P.smooth) hab (d.coefficients_cont P X hc ha hb)
  have eq (t) (ht : t ∈ Icc a b) :
      (fun r => D.value r t) =ᶠ[𝓝 0] d.density P.g P.p t (X.y t) (X.dy t) := by
    let x := extChartAt I4 P.p (γ t)
    let y := d.components P.p t (X.y t)
    have hn : Tendsto (bendPos P.g x y) (𝓝 0) (𝓝 x) := by
      have h := (parab_initial x y (bendA P.g x y)).continuousAt.tendsto
      rw [parab_zero] at h
      exact h
    filter_upwards [hn.eventually (P.point t ht).2.2] with r hr
    rw [hD t ht r]
    change P.G (bendPos P.g x y r) = P.g (bendPos P.g x y r) at hr
    let v := bendVel P.g x (d.speed P.p t) y (d.raw P.g P.p t (X.y t) (X.dy t)) r
    exact congrArg (fun G : Form (Space 4) => (1 + G v v)/2) hr
  refine ⟨D,?_,?_,?_⟩
  · funext r
    exact intervalIntegral.integral_congr (fun t ht =>
      (hD t (by rwa [uIcc_of_le hab] at ht) r).symm)
  · intro t ht
    have h := Icc_subset_Icc ha hb ht
    have hm : extChartAt I4 P.p (γ t) ∈ range I4 := mem_range_self _
    have hh := along_inner (X:=d.vec 0) (Y:=d.vec 0) (P.point t ht).1
    rw [← P.eq hm] at hh
    have hu := orthonormal_iff_ite.mp (d.ortho t h) 0 0
    refine (eq t ht).self_of_nhds.trans ?_
    simp only [density,bendValue,bendPos,bendVel,parab_zero,speed,← hh,hu,if_true]
    norm_num
  · intro t ht
    exact density_deriv₂ D t (eq t ht)
      (d.density_second (Icc_subset_Icc ha hb ht) (P.point t ht).1 P.eq (P.point t ht).2.1 _ _)

end ChordJacobi
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

def HasActionJet (F : ℝ → ℝ) (l q : ℝ) : Prop :=
  F 0 = l ∧ (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ F t) ∧ HasDerivAt (deriv F) q 0

theorem HasActionJet.add {F G : ℝ → ℝ} {l l' q q' : ℝ}
    (hf : HasActionJet F l q) (hg : HasActionJet G l' q') :
    HasActionJet (fun r => F r + G r) (l+l') (q+q') := by
  refine ⟨congrArg₂ (· + ·) hf.1 hg.1,?_,?_⟩
  · exact (hf.2.1.and hg.2.1).mono (fun _ h => h.1.add h.2)
  · apply (hf.2.2.fun_add hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.2.1,hg.2.1] with r hr hs
    exact deriv_fun_add hr hs

theorem jet_energy {a b : ℝ} (d : Density) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, d.value 0 t = 1) :
    HasActionJet (d.energy a b) (b-a) (∫ t in a..b, d.second 0 t) := by
  refine ⟨d.at_unit hab (fun t ht => h t (Ioo_subset_Icc_self ht)),
    Eventually.of_forall fun r => (d.diff hab r).differentiableAt,?_⟩
  rw [show deriv (d.energy a b) = _ from funext fun x => (d.diff hab x).deriv]
  exact diff_int hab (fun _ => d.c₁.comp (continuous_const.prodMk continuous_id)) d.c₂ d.d₂ 0

end BoundaryArea.LC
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

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance jetMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 3)

theorem cost_jet (hc : (height4.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    HasActionJet (d.cost P X) (b-a) (d.v.index a b X X) := by
  obtain ⟨D,hD,hu,he⟩ := d.cost_density P X hc ha hab hb
  have hj := jet_energy D hab hu
  rw [hD,← show (∫ t in a..b, D.second 0 t) = d.v.index a b X X from
    intervalIntegral.integral_congr (fun t ht => he t (by rwa [uIcc_of_le hab] at ht))]
  exact hj

end ChordJacobi
end BoundaryArea.Four
end
