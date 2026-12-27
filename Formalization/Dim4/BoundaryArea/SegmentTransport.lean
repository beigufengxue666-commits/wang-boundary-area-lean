import BoundaryArea.TransportChange

/-! 以任意最短弦两端的正规盘补齐相对光滑性，构造整条闭弦上的平行场。 -/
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

local instance pathTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem segment_model (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (ht : t ∈ Icc 0 L) : CurveModel I4 γ (Icc 0 L) t := by
  obtain ⟨g,d,he,r,hr,hrev⟩ := reverse_disk hc (γ t)
  have hk : min L r ∈ Ioc 0 r := ⟨lt_min hl hr,min_le_right _ _⟩
  rcases ht.1.eq_or_lt with h₀|h₀
  · subst t
    have hshort : UnitSegment γ (min L r) := fun s hs u hv =>
      hu s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ u ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
    obtain ⟨w,hw⟩ := hrev _ hk γ hshort rfl
    let f := fun s : ℝ => s • w
    have hf : f 0 = 0 := zero_smul _ _
    refine ⟨g,d.e ∘ f,he,?_,?_,?_⟩
    · rw [Function.comp_apply,hf,d.germ.origin]; exact d.metric
    · apply ContDiffAt.comp _ _ (show ContDiffAt ℝ 2 f 0 by unfold f; fun_prop)
      rw [hf]; exact d.smooth
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk.1)]
        with s hs h
      exact hw s ⟨hs.1,le_of_lt h⟩
  rcases ht.2.eq_or_lt with h₁|h₁
  · subst t
    have hshort := hu.backwards le_rfl (min_le_left L r)
    obtain ⟨w,hw⟩ := hrev _ hk _ hshort (by simp)
    let f := fun s : ℝ => (L-s) • w
    have hf : f L = 0 := by simp [f]
    refine ⟨g,d.e ∘ f,he,?_,?_,?_⟩
    · rw [Function.comp_apply,hf,d.germ.origin]; exact d.metric
    · apply ContDiffAt.comp _ _ (show ContDiffAt ℝ 2 f L by unfold f; fun_prop)
      rw [hf]; exact d.smooth
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (sub_lt_self L hk.1))] with s hs h
      have hsr : L-s ∈ Icc 0 (min L r) :=
        ⟨sub_nonneg.mpr hs.2,(sub_lt_comm.mp (show L-min L r < s from h)).le⟩
      simpa only [sub_sub_cancel] using hw _ hsr
  exact ⟨metricIn I4 (γ t),extChartAt I4 (γ t) ∘ γ,fun _ _ => rfl,
    interiorMetric I4 (hi ⟨h₀,h₁⟩),(segment_geodesic hu ⟨h₀,h₁⟩ hi).2.2.2,EventuallyEq.rfl⟩

theorem transport_segment (hc : (height4.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
    (w : TangentSpace I4 (γ 0)) :
    ∃ X : ∀ s, TangentSpace I4 (γ s), X 0 = w ∧ ∀ s ∈ Icc 0 L, ParallelAt I4 γ (Icc 0 L) X s :=
  parallel_prolong hl (fun _ ht =>
    (segment_model hc hl hu hi ht).local_field hu.cont (uniqueDiffOn_Icc hl) ht) w

end BoundaryArea.Four
end
