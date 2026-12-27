import Eight.Glue

/-! 把一张图内的有界一阶逼近乘以光滑截断。 -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology
namespace BoundaryArea.Patch
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {ι : Type*}
    {smooth : (M → ℝ) → Prop} {y : X → M} {r : X → ι → ℝ → M}
    {f : X → ℝ} {d : X → ι → ℝ} {R : Set X}

theorem cut (hr : ∀ x i, r x i 0 = y x)
    (ht : ∀ x i, Tendsto (r x i) (𝓝 0) (𝓝 (y x)))
    (b : M → ℝ) (db : X → ι → ℝ) (a : ℕ → M → ℝ) (da : ℕ → X → ι → ℝ)
    (hb : smooth b) (ha : ∀ n, smooth (fun z => b z * a n z))
    (hdb : ∀ x i, HasDerivAt (b ∘ r x i) (db x i) 0)
    (hda : ∀ n x, y x ∈ tsupport b → ∀ i, HasDerivAt (a n ∘ r x i) (da n x i) 0)
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hbb : ∀ x, |b (y x)| ≤ B ∧ ∀ i, |db x i| ≤ B)
    (hba : ∀ n x, y x ∈ tsupport b → |a n (y x)| ≤ A ∧ ∀ i, |da n x i| ≤ A)
    (hv : ∀ x, y x ∈ tsupport b → Tendsto (fun n => a n (y x)) atTop (𝓝 (f x)))
    (hd : ∀ x ∈ R, y x ∈ tsupport b → ∀ i, Tendsto (fun n => da n x i) atTop (𝓝 (d x i)))
    (q : X) (hy : Continuous y) (hq : b =ᶠ[𝓝 (y q)] 1) :
    ∃ U ∈ 𝓝 q, Nonempty (Local smooth y r f d R U) := by
  have kill (x) (hx : y x ∉ tsupport b) : b (y x) = 0 ∧ ∀ i, db x i = 0 := by
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    refine ⟨he.eq_of_nhds,fun i => ?_⟩
    exact (hdb x i).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (he.comp_tendsto (ht x i)))
  let D := fun n x i => db x i * a n (y x) + b (y x) * da n x i
  have hD (n x i) : HasDerivAt ((fun z => b z * a n z) ∘ r x i) (D n x i) 0 := by
    by_cases hx : y x ∈ tsupport b
    · have h := (hdb x i).mul (hda n x hx i)
      simp only [Function.comp_apply,hr] at h
      exact h
    · obtain ⟨h₁,h₂⟩ := kill x hx
      rw [show D n x i = 0 by simp [D,h₁,h₂]]
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [(ht x i).eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with t ht'
      simp only [Function.comp_apply,show b (r x i t) = 0 from ht',zero_mul]
  have hbd (n x) :
      |b (y x) * a n (y x)| ≤ B*A+B*A ∧ ∀ i, |D n x i| ≤ B*A+B*A := by
    obtain ⟨hb₁,hb₂⟩ := hbb x
    by_cases hx : y x ∈ tsupport b
    · obtain ⟨ha₁,ha₂⟩ := hba n x hx
      constructor
      · rw [abs_mul]
        exact (mul_le_mul hb₁ ha₁ (abs_nonneg _) hB).trans
          (le_add_of_nonneg_right (mul_nonneg hB hA))
      intro i
      unfold D
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hb₂ i) ha₁ (abs_nonneg _) hB)
        (mul_le_mul hb₁ (ha₂ i) (abs_nonneg _) hB)
    obtain ⟨h₁,h₂⟩ := kill x hx
    simp only [D,h₁,h₂,zero_mul,zero_add,abs_zero]
    exact ⟨by positivity,fun _ => by positivity⟩
  let u : Sequence smooth y r := ⟨fun n z => b z * a n z,D,ha,hD,
    B*A+B*A,by positivity,hbd⟩
  let U := {x | b =ᶠ[𝓝 (y x)] 1}
  have hU : U ∈ 𝓝 q := hy.continuousAt.preimage_mem_nhds
    (eventually_eventually_nhds.mpr hq)
  refine ⟨U,hU,⟨u,b,db,hb,hdb,⟨B,hB,hbb⟩,?_,?_,?_⟩⟩
  · intro x hx
    have he : b =ᶠ[𝓝 (y x)] 1 := hx
    refine ⟨he.eq_of_nhds,fun i => ?_⟩
    exact (hdb x i).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (he.comp_tendsto (ht x i)))
  · intro x
    by_cases hx : y x ∈ tsupport b
    · exact (hv x hx).const_mul _
    simp only [u,(kill x hx).1,zero_mul]
    exact tendsto_const_nhds
  · intro x hR i
    by_cases hx : y x ∈ tsupport b
    · exact ((hv x hx).const_mul _).add ((hd x hR hx i).const_mul _)
    obtain ⟨h₁,h₂⟩ := kill x hx
    simp only [u,D,h₁,h₂,zero_mul,zero_add]
    exact tendsto_const_nhds

end BoundaryArea.Patch
end
