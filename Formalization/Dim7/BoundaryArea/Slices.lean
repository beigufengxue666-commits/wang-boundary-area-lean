import BoundaryArea.Parametrization
import BoundaryArea.Regular
import BoundaryArea.Hemisphere

/-! 固定极点处理割迹。若单值且非临界的点可逐点落入换元图，则图的并满测。
参数化到边界时不要求极点属于这组图。 -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped NNReal
namespace BoundaryArea.Intrinsic
open Cut Angle

variable {M : Type*} [MetricSpace M] {S : Set M} {ι P : Type*} [TopologicalSpace P]
    {m : ℕ}

abbrev Direction (m : ℕ) := UnitDir (Space (m+1))

structure Slices (P : Type*) [TopologicalSpace P] (c : Parametrization S m ι)
    (p : S) (G : Set S) where
  R : ι → Space m → Set (Direction m)
  A : ι → Space m → Direction m → Space m →L[ℝ] ℝ
  arr : ∀ i, ∀ z ∈ c.U i, Arrival (Space m) P (Space (m+1) × Space (m+1)) (R i z) (A i z)
  supp : ∀ i, ∀ z ∈ c.U i, ∀ u ∈ R i z, ∃ y : M,
    dist (p:M) y + dist y (c.j i z : M) = dist (p:M) (c.j i z : M) ∧
    HasFDerivAt (fun w => dist y (c.j i w : M)) (A i z u) z
  endmap : ι → ℕ → Endpoint (Space m)
  regular : ∀ i, ∀ z ∈ c.U i, c.j i z ≠ p → (R i z).Subsingleton →
    (∀ k, ∀ u ∈ (endmap i k).D, (endmap i k).X u = z → ((endmap i k).dX u).det ≠ 0) →
    c.j i z ∈ G

theorem Slices.full [MeasurableSpace M] [BorelSpace M] [Countable ι] [T2Space P]
    {c : Parametrization S m ι} {p : S} {G : Set S} (d : Slices P c p G) (hm : 0 < m) :
    ∀ᵐ y ∂μH[(m:ℝ)], y ∈ G := by
  haveI : (μH[(m:ℝ)] : Measure (Space m)).IsAddHaarMeasure := by
    simpa [Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space m):ℝ)] : Measure (Space m)).IsAddHaarMeasure)
  have h : ∀ᵐ y ∂μH[(m:ℝ)], y ≠ p → y ∈ G := by
    apply c.ae
    intro i
    have hl : LipschitzOnWith 0 (fun _ : Space m => (p:M)) (c.U i) :=
      (LipschitzWith.const _).lipschitzOnWith
    have hr : LipschitzOnWith (c.K i) (fun z => (c.j i z : M)) (c.U i) :=
      fun _ hx _ hy => c.lip i hx hy
    rw [← ae_restrict_iff' (c.op i).measurableSet]
    apply Cut.cover μH[(m:ℝ)] (c.op i) hl hr (d.R i) (d.A i) (d.arr i) _
      (d.endmap i) {z | c.j i z ≠ p → c.j i z ∈ G}
    · exact fun z hz hs he hp => d.regular i z hz hp hs he
    · intro z hz u hu
      obtain ⟨y,he,hd⟩ := d.supp i z hz u hu
      refine ⟨p,y,by simpa using he,?_⟩
      exact hd.const_add _
  haveI := Measure.noAtoms_hausdorff (X:=S) (show (0:ℝ) < m by exact_mod_cast hm)
  have hn : ∀ᵐ y ∂μH[(m:ℝ)], y ≠ p := by
    rw [ae_iff]
    simp
  filter_upwards [h,hn] with y hy hn
  exact hy hn

end BoundaryArea.Intrinsic
