import BoundaryArea.BeamUnique

/-! 沿弦标架中径向场和横向场的和满足与真实角向微分相同的一阶方程。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


theorem JacobiSystem.add_radial (h : JacobiSystem g x v Y Z t) (b : ℝ)
    {e : ℝ → E} (he : HasDerivAt e (-gamma g (x t) (v t) (e t)) t) (hv : e t = v t) :
    JacobiSystem g x v (fun s => (s*b) • e s + Y s) (fun s => b • e s + Z s) t := by
  have h₁ := (((hasDerivAt_id' t).mul_const b).smul he).add h.1
  have h₂ := (he.const_smul b).add h.2
  refine ⟨?_,?_⟩
  · convert h₁ using 1
    simp only [map_add,map_smul,one_mul,smul_neg]
    abel
  · convert h₂ using 1
    simp only [hv,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      equal_slots,smul_zero,zero_add,smul_neg]
    abel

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoF1 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace ChordJacobi
variable (d : ChordJacobi γ L)

def combined (q : M) (b : ℝ) (w : Coeff 3) (s : ℝ) :=
  (s*b) • alongChart I4 γ q (d.vec 0) s + alongChart I4 γ q (d.field w) s

def combinedRate (q : M) (b : ℝ) (w : Coeff 3) (s : ℝ) :=
  b • alongChart I4 γ q (d.vec 0) s + alongChart I4 γ q (d.rate w) s

theorem combined_cont (q : M) (hq : γ t ∈ (extChartAt I4 q).source) (ht : t ∈ Icc 0 L)
    (b : ℝ) (w : Coeff 3) :
    ContinuousWithinAt (d.combined q b w) (Icc 0 L) t ∧
    ContinuousWithinAt (d.combinedRate q b w) (Icc 0 L) t := by
  have hv := (d.parallel 0 t ht q hq).continuousWithinAt
  obtain ⟨h₁,h₂⟩ := d.equation ht w
  exact ⟨((continuousWithinAt_id.mul continuousWithinAt_const).smul hv).add
    (h₁ q hq).continuousWithinAt,(continuousWithinAt_const.smul hv).add
    (h₂ q hq).continuousWithinAt⟩

theorem radial_coordinates {q : M} (hq : γ t ∈ (extChartAt I4 q).source)
    {g : Space 4 → Form (Space 4)} (he : EqOn g (metricIn I4 q) (range I4))
    (hg : MetricAt g (extChartAt I4 q (γ t))) (X : ∀ s, TangentSpace I4 (γ s)) :
    let V := d.vec 0
    let A := gamma g (extChartAt I4 q (γ t))
    let B := fderiv ℝ (gamma g) (extChartAt I4 q (γ t))
    (trivAt I4 q).continuousLinearMapAt ℝ (γ t) (operator I4 (γ t) (V t) (X t)) =
      curvatureForm A B (alongChart I4 γ q X t)
        (alongChart I4 γ q V t) (alongChart I4 γ q V t) := by
  have h (W : ∀ s, TangentSpace I4 (γ s)) :
      liftAt I4 q (γ t) (alongChart I4 γ q W t) = W t :=
    (trivAt I4 q).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hq) _
  have hh := riemann_in_chart hq (alongChart I4 γ q X t) (alongChart I4 γ q (d.vec 0) t)
    (alongChart I4 γ q (d.vec 0) t)
  rw [h,h,← operator_riemann,curvature_extension (x:=extChartAt I4 q (γ t)) he (I4).uniqueDiffOn (mem_range_self _) hg] at hh
  dsimp only
  rw [hh]
  exact (trivAt I4 q).continuousLinearMapAt_symmL (R:=ℝ) (in_triv hq) _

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoF2 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]
namespace ChordJacobi
variable (d : ChordJacobi γ L)
variable {q : M}

theorem vec_velocity (ht : t ∈ Ioo 0 L) (hq : γ t ∈ (extChartAt I4 q).source) :
    alongChart I4 γ q (d.vec 0) t = deriv (extChartAt I4 q ∘ γ) t := by
  have hm := segment_geodesic d.unit ht d.inside
  rw [(hm.1 q hq).1.deriv,alongChart,d.actual t ht]

theorem combined_system (ht : t ∈ Ioo 0 L) (hq : γ t ∈ (extChartAt I4 q).source)
    {g : Space 4 → Form (Space 4)} (he : EqOn g (metricIn I4 q) (range I4))
    (hg : MetricAt g (extChartAt I4 q (γ t))) (b : ℝ) (w : Coeff 3) :
    let x := extChartAt I4 q ∘ γ
    JacobiSystem g x (deriv x) (d.combined q b w) (d.combinedRate q b w) t := by
  have h : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h' := Ioo_subset_Icc_self ht
  have hΓ := gamma_extension (x:=extChartAt I4 q (γ t)) he (I4).uniqueDiffOn (mem_range_self _) hg
  have hE := (d.parallel 0 t h' q hq).hasDerivAt h
  rw [derivWithin_of_mem_nhds h,hΓ] at hE
  have hV := d.vec_velocity ht hq
  obtain ⟨h₁,h₂⟩ := d.equation h' w
  have hy := (h₁ q hq).hasDerivAt h
  have hz := (h₂ q hq).hasDerivAt h
  rw [derivWithin_of_mem_nhds h,hΓ] at hy hz
  have hR := d.radial_coordinates hq he hg (d.field w)
  dsimp only at hR
  rw [← d.tangent t,map_neg,hR,hV] at hz
  have hj : JacobiSystem g (extChartAt I4 q ∘ γ) (deriv (extChartAt I4 q ∘ γ))
      (alongChart I4 γ q (d.field w)) (alongChart I4 γ q (d.rate w)) t := ⟨hy,hz⟩
  exact hj.add_radial b hE hV

end ChordJacobi

end BoundaryArea.Four
end
