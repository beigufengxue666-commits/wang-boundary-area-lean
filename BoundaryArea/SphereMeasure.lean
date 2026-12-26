import BoundaryArea.Cap
import BoundaryArea.Surface

/-! 余维一球面上的 Hausdorff 测度有限且有满支撑，赤道为零测集。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace BoundaryArea.Angle
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem drop_open_at (x : UnitDir E) (s : Set (UnitDir E)) (hs : s ∈ 𝓝 x) :
    drop x '' s ∈ 𝓝 (drop x x) := by
  have h₀ : drop x x = 0 := by
    ext
    simp [drop,self]
  rw [h₀]
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hs
  let f : Plane x → E := fun v => (v:E) + Real.sqrt (1-‖v‖^2) • (x:E)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = (x:E) := by simp [f]
  have hn : ∀ᶠ v in 𝓝 (0:Plane x), f v ∈ ball (x:E) ε :=
    hf.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [he,mem_ball,dist_self]))
  filter_upwards [hn,ball_mem_nhds (0 : Plane x) zero_lt_one] with v hv hw
  have hv' : inner ℝ (v:E) (x:E) = 0 :=
    mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hp : 0 ≤ 1 - ‖v‖^2 := by
    rw [mem_ball,dist_zero_right] at hw
    nlinarith only [hw,norm_nonneg v]
  have hy : f v ∈ UnitDir E := by
    rw [UnitDir,mem_sphere,dist_zero_right]
    have hh : ‖f v‖^2 = 1 := by
      unfold f
      rw [norm_add_sq_real,real_inner_smul_right,hv',norm_smul,unit,Real.norm_eq_abs,
        mul_one,sq_abs,Real.sq_sqrt hp]
      change ‖v‖^2 + _ + _ = _
      ring
    nlinarith only [hh,norm_nonneg (f v)]
  refine ⟨⟨f v,hy⟩,hb hv,?_⟩
  apply Subtype.ext
  change f v - inner ℝ (f v) (x:E) • (x:E) = (v:E)
  unfold f
  rw [inner_add_left,real_inner_smul_left,hv',self,mul_one,zero_add,add_sub_cancel_right]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m : ℕ} [Fact (finrank ℝ E = m+1)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem plane_dim (x : UnitDir E) : finrank ℝ (Plane x) = m :=
  finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp ((unit x).trans_ne one_ne_zero))

theorem sphere_finite : IsFiniteMeasure (μH[(m:ℝ)] : Measure (UnitDir E)) := by
  haveI : IsLocallyFiniteMeasure (μH[(m:ℝ)] : Measure (UnitDir E)) := by
    refine ⟨fun x => chart_local_finite (plane_dim (m:=m) x)
      (drop_lip x).continuous.continuousAt (ball_mem_nhds x (by norm_num : (0:ℝ)<1/2))
      (K:=2) (drop_lower x)⟩
  infer_instance

theorem sphere_positive (x : UnitDir E) {s : Set (UnitDir E)} (hs : s ∈ 𝓝 x) :
    0 < μH[(m:ℝ)] s :=
  chart_positive (plane_dim x) (drop_lip x) (drop_open_at x) hs

theorem equator_zero (x : UnitDir E) :
    μH[(m:ℝ)] {y : UnitDir E | inner ℝ (y:E) (x:E) = 0} = 0 := by
  let S := {y : UnitDir E | inner ℝ (y:E) (x:E) = 0}
  have hi : (Subtype.val : UnitDir E → E) '' S ⊆
      (Subtype.val : Plane x → E) '' sphere 0 1 := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨⟨y,mem_orthogonal_singleton_iff_inner_left.mpr hy⟩,?_,rfl⟩
    rw [mem_sphere,dist_zero_right]
    exact unit y
  have h := measure_mono (μ := μH[(m:ℝ)]) hi
  rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)),
      isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _))] at h
  have hm := plane_dim (m:=m) x
  have ht : μH[(m:ℝ)] (sphere (0:Plane x) 1) = 0 := by
    rw [← hm]
    exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
  exact le_zero_iff.mp (h.trans_eq ht)

end BoundaryArea.Angle
