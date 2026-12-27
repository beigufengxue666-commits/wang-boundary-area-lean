import Eight.Lipschitz
import Eight.Mollify

/-! 正则距离函数在任意边界图中的 C¹ 正则性与 Lipschitz 延拓。 -/
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance profTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Approx

def par (q : (I8).boundary M) (y : M) :=
  projectWall (extChartAt I8 (q:M) y)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem other_chart (q x : (I8).boundary M) (hx : x ∈ regularImage hc c p)
    {a : Space 7} (hs : (x:M) ∈ (extChartAt I8 (q:M)).source)
    (ha : extChartAt I8 (q:M) (x:M) = wall a)
    {j : Space 7 → (I8).boundary M} (hj : ContinuousAt j a) (he : j a = x)
    (hj' : ∀ᶠ z in 𝓝 a, (j z:M) = (extChartAt I8 (q:M)).symm (wall z)) :
    ContDiffAt ℝ 1 (fun t => profile (p:M) (j t:M)) a := by
  let φ := extChartAt I8 (q:M)
  let ψ := extChartAt I8 (x:M)
  let T := projectWall ∘ ψ ∘ φ.symm ∘ wall
  have hx₀ : (x:M) ∈ ψ.source := mem_extChartAt_source _
  have hm : ContDiffWithinAt ℝ 1 (ψ ∘ φ.symm) (range I8) (wall a) := by
    rw [← ha]
    exact (change_smooth hs hx₀).of_le (by norm_num)
  have hT : ContDiffAt ℝ 1 T a := by
    have h₀ : ContDiffAt ℝ 1 ((ψ ∘ φ.symm) ∘ wall) a := by
      rw [← contDiffWithinAt_univ]
      exact hm.comp a wall.contDiff.contDiffWithinAt (fun y _ => wall_range y)
    exact projectWall.contDiff.contDiffAt.comp a h₀
  have h₁ : T a = par x (x:M) := by
    change projectWall (ψ (φ.symm (wall a))) = projectWall (ψ (x:M))
    rw [← ha,φ.left_inv hs]
  have h₂ : ContDiffAt ℝ 1 (fun z => dist (p:M) (ψ.symm (wall z))) (T a) := by
    rw [h₁]
    exact regular_distance hc c p hx
  have h₃ : ContDiffAt ℝ 1 (fun z => dist (p:M) (j z:M)) a := by
    apply (h₂.comp a hT).congr_of_eventuallyEq
    have ht : Tendsto (fun z => (j z:M)) (𝓝 a) (𝓝 (x:M)) := by
      rw [← he]
      exact continuous_subtype_val.continuousAt.tendsto.comp hj.tendsto
    filter_upwards [hj',ht (extChartAt_source_mem_nhds' hx₀)] with z hz hzs
    have hq : ψ (j z:M) 0 = 0 :=
      (wall_chart (show (j z:M) ∈ ψ.source from hzs)).mp (j z).property
    change dist (p:M) (j z:M) = dist (p:M) (ψ.symm (wall (projectWall (ψ (φ.symm (wall z))))))
    rw [← hz,wall_project hq,ψ.left_inv hzs]
  exact contDiffAt_const.sub ((h₃.pow 2).div_const 2)

theorem extend (q : (I8).boundary M) :
    ∃ (H : Space 7 → ℝ) (K : ℝ≥0), LipschitzWith K H ∧
      ∀ᶠ x : (I8).boundary M in 𝓝 q, H (par q (x:M)) = profile (p:M) (x:M) ∧
        (x ∈ regularImage hc c p → ContDiffAt ℝ 1 H (par q (x:M))) := by
  obtain ⟨U,j,B,hj,ho,hq,hj'⟩ := differentiable_patch q
  let f := fun z => profile (p:M) (j z:M)
  have h : LipschitzOnWith (⟨diam (univ : Set M),diam_nonneg⟩ * B) f U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine ((profile_lipschitz (p:M)).dist_le_mul (j x:M) (j y:M)).trans ?_
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj.dist_le_mul x hx y hy) (by positivity)
  obtain ⟨H,hH,hf⟩ := h.extend_real
  refine ⟨H,_,hH,?_⟩
  filter_upwards [hq] with x hx
  obtain ⟨a,ha,rfl⟩ := hx
  have he : par q (j a:M) = a := by
    rw [par,(hj' a ha).2.2]
    rfl
  rw [he]
  refine ⟨(hf ha).symm,fun hx => ?_⟩
  have hw := ho.mem_nhds ha
  have hd := other_chart hc c p q (j a) hx (hj' a ha).2.1 (hj' a ha).2.2
    (hj.continuousOn.continuousAt hw) rfl
    ((eventually_mem_set.mpr hw).mono fun z hz => (hj' z hz).1)
  exact hd.congr_of_eventuallyEq (hf.eventuallyEq_of_mem hw).symm

end Approx

end BoundaryArea.Eight
end
