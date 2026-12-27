import BoundaryArea.SphereMeasure
import BoundaryArea.Rigidity

/-! # 不使用外加归一化系数的球面半球公式 -/
noncomputable section
open Metric Set Module Filter Topology MeasureTheory
open scoped ENNReal
namespace BoundaryArea.Angle
open Intrinsic Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def facing (c : UnitDir E) := {u : UnitDir E | 0 < inner ℝ (u:E) (c:E)}

theorem facing_open (c : UnitDir E) : IsOpen (facing c) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

def antipode (x : UnitDir E) : UnitDir E := ⟨-(x:E),by simp [UnitDir]⟩

omit [InnerProductSpace ℝ E] in
theorem antipode_iso : Isometry (antipode (E:=E)) :=
  Isometry.of_dist_eq fun x y => dist_neg_neg (x:E) (y:E)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m : ℕ} [Fact (finrank ℝ E = m+1)]

def directions (m : ℕ) (c : UnitDir E) := (μH[(m:ℝ)]).restrict (facing c)

theorem dir_finite (c : UnitDir E) : IsFiniteMeasure (directions m c) := by
  haveI := sphere_finite (E:=E) (m:=m)
  unfold directions
  infer_instance

theorem dir_support (c : UnitDir E) :
    Supports (directions m c) (fun u => (u:E)) (c:E) := by
  intro θ ht hi ε hε
  let x : UnitDir E := ⟨θ,by rw [UnitDir,mem_sphere,dist_zero_right,ht]⟩
  let S := {u : UnitDir E | dist θ (u:E) < ε}
  have hs : IsOpen S := isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
  change 0 < directions m c S
  rw [directions,Measure.restrict_apply hs.measurableSet]
  exact sphere_positive x ((hs.inter (facing_open c)).mem_nhds
    ⟨show dist θ θ < ε by rwa [dist_self],hi⟩)

theorem half_area (c : UnitDir E) :
    2*(directions m c).real univ = (μH[(m:ℝ)] (sphere (0:E) 1)).toReal := by
  let μ : Measure (UnitDir E) := μH[(m:ℝ)]
  haveI : IsFiniteMeasure μ := sphere_finite
  have he : (facing c)ᶜ =ᵐ[μ] antipode ⁻¹' facing c := by
    have hne : ∀ᵐ x : UnitDir E ∂μ, inner ℝ (x:E) (c:E) ≠ 0 := by
      rw [ae_iff]
      simpa [μ] using equator_zero (m:=m) c
    filter_upwards [hne] with x hx
    change (¬ 0 < inner ℝ (x:E) (c:E)) = (0 < inner ℝ (-(x:E)) (c:E))
    rw [inner_neg_left,neg_pos]
    exact propext ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hx,fun h => not_lt.mpr h.le⟩
  have h := measureReal_compl (μ := μ) (facing_open c).measurableSet
  rw [measureReal_congr he] at h
  have hs : Function.Surjective (antipode (E:=E)) := by
    intro y
    exact ⟨antipode y,Subtype.ext (neg_neg (y:E))⟩
  simp only [Measure.real_def,μ,antipode_iso.hausdorffMeasure_preimage (Or.inr hs),hs.range_eq,inter_univ] at h
  rw [← subspace_area,directions,Measure.real_def,Measure.restrict_apply_univ]
  change 2*(μH[(m:ℝ)] (facing c)).toReal =
    (μH[(m:ℝ)] (univ : Set (UnitDir E))).toReal
  linarith only [h]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem shifted_sphere (c : E) (k : ℕ) :
    μH[(k:ℝ)] (sphere c 1) = μH[(k:ℝ)] (sphere (0:E) 1) := by
  have he : (fun x => x + c) '' sphere (0:E) 1 = sphere c 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [mem_sphere,dist_eq_norm] using hx
    · intro hy
      exact ⟨y-c,by simpa [mem_sphere,dist_eq_norm] using hy,sub_add_cancel y c⟩
  rw [← he]
  exact (show Isometry (fun x => x+c) from Isometry.of_dist_eq
    (fun _ _ => dist_add_right _ _ _)).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) _

end BoundaryArea.Angle
