import BoundaryArea.Opposite
import BoundaryArea.LogSegment
import BoundaryArea.InteriorDisk
import BoundaryArea.UnitSegment

/-! 一条单位速距离线在内点附近由同一个速度向量描述，时间可取正负。 -/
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

theorem interior_radial (h : UnitSegment γ L) (ht : t ∈ Ioo 0 L) (hi : γ t ∈ I.interior M) :
    let p := γ t
    ∃ (d : NormalDisk (metricIn I p) (extChartAt I p p)) (w : E),
      metricIn I p (extChartAt I p p) w w = 1 ∧
        ∀ᶠ s in 𝓝 t, extChartAt I p (γ s) = d.e ((s-t) • w) := by
  let p := γ t
  obtain ⟨d,hd⟩ := center_disk hi
  have hg := (metricIn_order (k:=3) I p).contDiffAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR,hseg⟩ := d.log_segment (fun _ _ => rfl) hg hd
  let r := min R (min t (L-t))
  have hr : 0 < r := lt_min hR (lt_min ht.1 (sub_pos.mpr ht.2))
  have h₀ : r ∈ Ioc 0 R := ⟨hr,min_le_left _ _⟩
  have h₁ : r ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₂ : t+r ≤ L := by
    have : r ≤ L-t := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨v,hv,ha⟩ := hseg r h₀ (fun s => γ (t+s)) (by simp) (h.forwards ht.1.le h₂)
  obtain ⟨w,hw,hb⟩ := hseg r h₀ (fun s => γ (t-s)) (by simp) (h.backwards ht.2.le h₁)
  have hopp : w = -v := by
    apply d.opposite (fun _ _ => rfl) hv hw
    filter_upwards [Ioc_mem_nhdsGT hr] with a ha'
    have h₃ := Ioc_subset_Icc_self ha'
    have h₄ : t+a ∈ Icc 0 L := ⟨by linarith [ht.1,h₃.1],by linarith [h₃.2]⟩
    have h₅ : t-a ∈ Icc 0 L := ⟨by linarith [h₃.2],by linarith [ht.2,h₃.1]⟩
    obtain ⟨hu,hew,_⟩ := ha a h₃
    obtain ⟨hz,hez,_⟩ := hb a h₃
    rw [radial,radial,← hew,← hez]
    refine ⟨mem_range_self _,mem_range_self _,?_⟩
    rw [PartialEquiv.left_inv _ hu,PartialEquiv.left_inv _ hz,h _ h₄ _ h₅,
      abs_of_nonneg (by linarith [h₃.1])]
    ring
  refine ⟨d,v,hv,?_⟩
  filter_upwards [Icc_mem_nhds (show t-r < t by linarith) (show t < t+r by linarith)]
    with s hs
  rcases le_total t s with hts | hst
  · have he := (ha (s-t) ⟨sub_nonneg.mpr hts,by linarith [hs.2]⟩).2.1
    rwa [show t+(s-t) = s by ring] at he
  · have he := (hb (t-s) ⟨sub_nonneg.mpr hst,by linarith [hs.1]⟩).2.1
    rwa [sub_sub_cancel,hopp,smul_neg,← neg_smul,neg_sub] at he

end BoundaryArea.LC
