import BoundaryArea.InteriorRadial

/-! 两条从同一点出发的最短线在同一正时刻相遇，则此后在公共定义域内相合。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]

    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {L t : ℝ}


theorem agree_right {η : ℝ → M} (h : UnitSegment γ L) (k : UnitSegment η L)
    (ht : t ∈ Ioo 0 L) (hi : γ t ∈ I.interior M)
    (h₀ : γ 0 = η 0) (he : γ t = η t) :
    γ =ᶠ[𝓝[>] t] η := by
  let p := γ t
  let φ := extChartAt I p
  obtain ⟨d,hd⟩ := center_disk hi
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR,hseg⟩ := d.log_segment (fun _ _ => rfl) hg hd
  let r := min R (min t (L-t))
  have hr : 0 < r := lt_min hR (lt_min ht.1 (sub_pos.mpr ht.2))
  have hR' : r ∈ Ioc 0 R := ⟨hr,min_le_left _ _⟩
  have h₁ : r ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₂ : t+r ≤ L := by
    have : r ≤ L-t := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨w,hw,hb⟩ := hseg r hR' (fun s => γ (t-s)) (by simp) (h.backwards ht.2.le h₁)
  have extend (ξ : ℝ → M) (k' : UnitSegment ξ L) (hz : γ 0 = ξ 0) (hp : γ t = ξ t) :
      ∀ a ∈ Icc 0 r, ξ (t+a) = φ.symm (d.e (a • (-w))) := by
    obtain ⟨v,hv,ha⟩ := hseg r hR' (fun s => ξ (t+s)) (by simpa using hp.symm)
      (k'.forwards ht.1.le h₂)
    have hopp : v = -w := by
      apply d.opposite (fun _ _ => rfl) hw hv
      filter_upwards [Ioc_mem_nhdsGT hr] with a ha'
      have h₃ := Ioc_subset_Icc_self ha'
      have h₄ : t+a ∈ Icc 0 L := ⟨by linarith [ht.1,h₃.1],by linarith [h₃.2]⟩
      have h₅ : t-a ∈ Icc 0 L := ⟨by linarith [h₃.2],by linarith [ht.2,h₃.1]⟩
      obtain ⟨hu,hew,_⟩ := ha a h₃
      obtain ⟨hz',hez,_⟩ := hb a h₃
      rw [radial,radial,← hew,← hez]
      refine ⟨mem_range_self _,mem_range_self _,?_⟩
      rw [PartialEquiv.left_inv _ hz',PartialEquiv.left_inv _ hu]
      have ht' := Ioo_subset_Icc_self ht
      have ho : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,ht.1.le.trans ht.2.le⟩
      apply le_antisymm
      · have H := dist_triangle (γ (t-a)) (γ t) (ξ (t+a))
        rw [h _ h₅ _ ht',hp,k' _ ht' _ h₄,
          abs_of_nonpos (by linarith [h₃.1] : t-a-t ≤ 0),
          abs_of_nonpos (by linarith [h₃.1] : t-(t+a) ≤ 0)] at H
        linarith
      · have H := dist_triangle (γ 0) (γ (t-a)) (ξ (t+a))
        rw [h _ ho _ h₅,hz,k' _ ho _ h₄,zero_sub,zero_sub,abs_neg,abs_neg,
          abs_of_nonneg h₄.1,abs_of_nonneg h₅.1] at H
        linarith
    intro a ha'
    obtain ⟨hsrc,heq,_⟩ := ha a ha'
    rw [← hopp,← heq,φ.left_inv hsrc]
  filter_upwards [Ioc_mem_nhdsGT (show t < t+r by linarith)] with s hs
  have hx : s-t ∈ Icc 0 r := ⟨sub_nonneg.mpr hs.1.le,by linarith [hs.2]⟩
  have hh := (extend γ h rfl rfl _ hx).trans (extend η k h₀ he _ hx).symm
  rwa [show t+(s-t) = s by ring] at hh

end BoundaryArea.LC
