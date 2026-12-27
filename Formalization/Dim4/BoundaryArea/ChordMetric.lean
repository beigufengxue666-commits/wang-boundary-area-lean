import BoundaryArea.GlobalPolar

/-! 全局拉回在内点等于中心图中的严格微分拉回。开段上的横向 Jacobi 恒等式自动延续到整条闭弦。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance centeredBeamTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem FullPolar.center (h : FullPolar c A) (hz : z ∈ A.toFlow.D)
    (hi : A.F z ∈ (I4).interior M) :
    let B := extChartAt I4 (A.F z) ∘ A.F
    HasStrictFDerivAt B (fderiv ℝ B z) z ∧ ∀ a b, centerPull I4 A.F z a b = A.G z a b := by
  obtain ⟨_,_,_,hg,_,hd,he⟩ := h.metric z hz
  obtain ⟨hm,hk⟩ := mem_of_mem_nhdsWithin hz he
  rw [hk]
  exact hm.pull hd hg hi

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem beam_inside (hs : ShortCharts ((I4).interior M))
    {l : ℝ} (hl : 0 < l) (ht : l • (θ:Space 4) ∈ A.toFlow.D) {s : ℝ}
    (hu : s ∈ Ioo 0 l) :
    s • (θ:Space 4) ∈ A.toFlow.D ∧ A.F (s • (θ:Space 4)) ∈ (I4).interior M := by
  have hv : s/l ∈ Ioo (0:ℝ) 1 := ⟨div_pos hu.1 hl,(div_lt_one hl).mpr hu.2⟩
  have hn : (θ:Space 4) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hh := A.toFlow.star_D ht (Ioo_subset_Icc_self hv)
  have hi := A.toFlow.before hs _ ht (smul_ne_zero hl.ne' hn) _ hv
  rw [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh hi
  exact ⟨hh,hi⟩

theorem variation_pair_continuous {l : ℝ} (v : Variation 3 l) (a b : Coeff 3) :
    Continuous (fun s => (v.A s *ᵥ a) ⬝ᵥ (v.A s *ᵥ b)) := by
  have hm (u : Coeff 3) (i : Fin 3) : Continuous (fun s => (v.A s *ᵥ u) i) := by
    simp only [mulVec,dotProduct]
    exact continuous_finset_sum _ fun j _ =>
      (continuous_iff_continuousAt.mpr (fun s => (v.first s i j).continuousAt)).mul continuous_const
  exact continuous_finset_sum _ fun i _ => (hm a i).mul (hm b i)

end BoundaryArea.Four
end

/-! 将开弦上未归一化的 Jacobi 内积等式传给闭弦，消除两端微分条件。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance chordTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

def OpenJacobi {l : ℝ} (A : Polar (Space 4) p) (θ : Dir) (v : Variation 3 l)
    (u : Space 4 → Coeff 3) : Prop :=
  ∀ s ∈ Ioo 0 l, ∀ a b, s^2 * (centerPull I4 A.F (s • (θ:Space 4)) a b -
    inner ℝ a b + u a ⬝ᵥ u b) = (v.J s *ᵥ u a) ⬝ᵥ (v.J s *ᵥ u b)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem FullPolar.closed_formula (h : FullPolar c A)
    (hs : ShortCharts ((I4).interior M)) {l : ℝ}
    (hl : 0 < l) (ht : l • (θ:Space 4) ∈ A.toFlow.D)
    {v : Variation 3 l} {u : Space 4 → Coeff 3} (hj : OpenJacobi A θ v u) :
    ∀ s ∈ Icc 0 l, ∀ a b, A.G (s • (θ:Space 4)) a b = inner ℝ a b +
      ((v.A s *ᵥ u a) ⬝ᵥ (v.A s *ᵥ u b) - u a ⬝ᵥ u b) := by
  intro s h₀ a b
  have hc : ContinuousOn (fun t : ℝ => A.G (t • (θ:Space 4)) a b) (Icc 0 l) := by
    apply (A.smoothMetric a b).comp (continuous_id.smul continuous_const).continuousOn
    intro t h₁
    have hw := A.toFlow.star_D ht (show t/l ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg h₁.1 hl.le,(div_le_one hl).mpr h₁.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at hw
  have hd : Continuous (fun t => inner ℝ a b +
      ((v.A t *ᵥ u a) ⬝ᵥ (v.A t *ᵥ u b) - u a ⬝ᵥ u b)) :=
    continuous_const.add ((variation_pair_continuous v (u a) (u b)).sub continuous_const)
  have hm : s ∈ closure (Ioo 0 l) := by rw [closure_Ioo hl.ne]; exact h₀
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  refine tendsto_nhds_unique_of_eventuallyEq ((hc s h₀).mono Ioo_subset_Icc_self)
    (hd.continuousWithinAt (s:=Ioo 0 l)) ?_
  filter_upwards [self_mem_nhdsWithin] with t h₁
  obtain ⟨hw,hi⟩ := beam_inside hs hl ht h₁
  have he := hj t h₁ a b
  rw [(h.center hw hi).2,v.jac,smul_mulVec,smul_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at he
  have ht' : t^2 ≠ 0 := (pow_pos h₁.1 2).ne'
  apply mul_left_cancel₀ ht'
  dsimp only
  linear_combination he

end BoundaryArea.Four
end
