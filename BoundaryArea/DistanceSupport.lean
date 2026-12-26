import BoundaryArea.LastSegment

/-! 把不同末段的支撑估计统一，然后对真实距离函数作正核卷积。 -/
noncomputable section
open Set Filter Metric MeasureTheory Topology Bundle Manifold
open scoped Manifold ContDiff
namespace BoundaryArea.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [MetricSpace M] {p : M} {j : E → M} {δ : ℝ} {x : E}

theorem BoundOn.union {U V : Set M} (a : BoundOn p j δ x U) (b : BoundOn p j δ x V) :
    BoundOn p j δ x (U ∪ V) := by
  obtain ⟨r,hr,K,hK,A,hA,h⟩ := a
  obtain ⟨s,hs,L,hL,B,hB,k⟩ := b
  refine ⟨min r s,lt_min hr hs,max K L,hK.trans (le_max_left _ _),max A B,
    max_lt hA hB,?_⟩
  intro y hy z hz he
  rcases hy with hu|hv
  · obtain ⟨g,hg,hg'⟩ := h y hu z (ball_subset_ball (min_le_left _ _) hz) he
    refine ⟨g,hg.trans (le_max_left _ _),fun v hv => ?_⟩
    apply (hg' v (lt_of_lt_of_le hv (min_le_left _ _))).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)) (sq_nonneg _)) _
  · obtain ⟨g,hg,hg'⟩ := k y hv z (ball_subset_ball (min_le_right _ _) hz) he
    refine ⟨g,hg.trans (le_max_right _ _),fun v hv => ?_⟩
    apply (hg' v (lt_of_lt_of_le hv (min_le_right _ _))).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) (sq_nonneg _)) _

variable [CompactSpace M]

theorem universal (hj : Continuous j) (h : LastRegular p j δ x) : BoundOn p j δ x univ := by
  refine isCompact_univ.induction_on (p:=BoundOn p j δ x) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,0,le_rfl,0,zero_lt_one,fun _ hy => False.elim hy⟩
  · intro U V huv hv
    obtain ⟨r,hr,K,hK,A,hA,hv⟩ := hv
    exact ⟨r,hr,K,hK,A,hA,fun _ hy => hv _ (huv hy)⟩
  · exact fun _ _ a b => a.union b
  · intro y _
    obtain ⟨U,hu,hU⟩ := at_last hj h y
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,hU⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I
theorem distance_supports (hj : Continuous j) (hd : 0 < δ) (ht : δ < dist p (j x))
    (h : LastRegular p j δ x) : ∃ R > 0, ∃ K ≥ 0, ∃ A < 1,
      SupportsOn (fun z => dist p (j z)) x R K A := by
  obtain ⟨r,hr,K,hK,A,hA,hf⟩ := universal hj h
  have hg : Continuous (fun z => dist p (j z)) := continuous_const.dist hj
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt.preimage_mem_nhds (lt_mem_nhds ht))
  refine ⟨min r s,lt_min hr hs,K,hK,A,hA,?_⟩
  intro z hz
  have ht' : δ < dist p (j z) := hs' (ball_subset_ball (min_le_right _ _) hz)
  obtain ⟨y,hy,he⟩ := Intrinsic.split I p (j z) (dist p (j z)-δ)
    ⟨sub_nonneg.mpr ht'.le,sub_le_self _ hd.le⟩
  have hl : LastPoint p j δ y z := ⟨by linarith only [hy,he],by linarith only [he]⟩
  obtain ⟨g,hg,hg'⟩ := hf y (mem_univ _) z (ball_subset_ball (min_le_left _ _) hz) hl
  exact ⟨g,hg,fun v hv => hg' v (lt_of_lt_of_le hv (min_le_left _ _))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem distance_smoothing (μ : Measure E) [μ.IsAddHaarMeasure]
    (hj : Continuous j) (hd : 0 < δ) (ht : δ < dist p (j x)) (h : LastRegular p j δ x) :
    let f := fun z => dist p (j z)
    ∃ K ≥ 0, ∃ ε > 0, ∃ B < 1, ∀ᶠ n in atTop, ContDiff ℝ ∞ (smooth μ f n) ∧
      ∀ y ∈ ball x ε, ∀ v : E,
        |fderiv ℝ (smooth μ f n) y v| ≤ B*‖v‖ ∧
        fderiv ℝ (fderiv ℝ (smooth μ f n)) y v v ≤ K*‖v‖^2 := by
  obtain ⟨R,hR,K,hK,A,hA,hf⟩ := distance_supports I hj hd ht h
  exact ⟨K,hK,local_bounds μ (continuous_const.dist hj) hf hR hK hA⟩

end BoundaryArea.Weak
