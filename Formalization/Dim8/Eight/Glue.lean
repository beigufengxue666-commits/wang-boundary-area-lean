import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 有限个局部逼近的合并。每次用 aⱼ+(1−b)uⱼ，aⱼ 逼近 bf。
在 b 局部等于一的区域无需假定 uⱼ 收敛。 -/
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology
namespace BoundaryArea.Patch
variable {X M : Type*} {ι : Type*}
    {smooth : (M → ℝ) → Prop} {y : X → M} {r : X → ι → ℝ → M}

structure Sequence (smooth : (M → ℝ) → Prop) (y : X → M) (r : X → ι → ℝ → M) where
  f : ℕ → M → ℝ
  d : ℕ → X → ι → ℝ
  regular : ∀ n, smooth (f n)
  rate : ∀ n x i, HasDerivAt (f n ∘ r x i) (d n x i) 0
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, |f n (y x)| ≤ B ∧ ∀ i, |d n x i| ≤ B

def Matches (u : Sequence smooth y r) (f : X → ℝ) (d : X → ι → ℝ) (R U : Set X) :=
  ∀ x ∈ U, Tendsto (fun n => u.f n (y x)) atTop (𝓝 (f x)) ∧
  (x ∈ R → ∀ i, Tendsto (fun n => u.d n x i) atTop (𝓝 (d x i)))

structure Local (smooth : (M → ℝ) → Prop) (y : X → M) (r : X → ι → ℝ → M)
    (f : X → ℝ) (d : X → ι → ℝ) (R U : Set X) where
  a : Sequence smooth y r
  b : M → ℝ
  db : X → ι → ℝ
  reg : smooth b
  deriv : ∀ x i, HasDerivAt (b ∘ r x i) (db x i) 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |b (y x)| ≤ C ∧ ∀ i, |db x i| ≤ C
  one : ∀ x ∈ U, b (y x) = 1 ∧ ∀ i, db x i = 0
  limit : ∀ x, Tendsto (fun n => a.f n (y x)) atTop (𝓝 (b (y x) * f x))
  slope : ∀ x ∈ R, ∀ i,
    Tendsto (fun n => a.d n x i) atTop (𝓝 (db x i * f x + b (y x) * d x i))

variable {f : X → ℝ} {d : X → ι → ℝ} {U V R : Set X}

theorem combine (hr : ∀ x i, r x i 0 = y x)
    (ha : ∀ a b c, smooth a → smooth b → smooth c →
      smooth (fun z => a z + (1-b z) * c z))
    (l : Local smooth y r f d R U) (u : Sequence smooth y r)
    (hu : Matches u f d R V) :
    ∃ v : Sequence smooth y r, Matches v f d R (U ∪ V) := by
  let g := fun n z => l.a.f n z + (1-l.b z) * u.f n z
  let D := fun n x i => l.a.d n x i +
    (-(l.db x i) * u.f n (y x) + (1-l.b (y x))*u.d n x i)
  have hg : ∀ n x i, HasDerivAt (g n ∘ r x i) (D n x i) 0 := by
    intro n x i
    have h := (l.a.rate n x i).add (((l.deriv x i).const_sub 1).mul (u.rate n x i))
    simp only [Function.comp_apply,hr] at h
    exact h
  have hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, |g n (y x)| ≤ B ∧ ∀ i, |D n x i| ≤ B := by
    obtain ⟨A,hA,h₁⟩ := l.a.bound
    obtain ⟨B,hB,h₂⟩ := u.bound
    obtain ⟨C,hC,h₃⟩ := l.bounded
    refine ⟨A+(C*B+(1+C)*B),by positivity,?_⟩
    intro n x
    have he : |1-l.b (y x)| ≤ 1+C := by
      simpa using (abs_sub _ _).trans (add_le_add (le_refl |(1:ℝ)|) (h₃ x).1)
    constructor
    · apply (abs_add_le _ _).trans
      refine add_le_add (h₁ n x).1 ?_
      rw [abs_mul]
      exact (mul_le_mul he (h₂ n x).1 (abs_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg hC hB))
    intro i
    apply (abs_add_le _ _).trans
    apply add_le_add ((h₁ n x).2 i)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg,abs_mul]
    exact add_le_add (mul_le_mul ((h₃ x).2 i) (h₂ n x).1 (abs_nonneg _) hC)
      (mul_le_mul he ((h₂ n x).2 i) (abs_nonneg _) (by positivity))
  refine ⟨⟨g,D,fun n => ha _ _ _ (l.a.regular n) l.reg (u.regular n),hg,hb⟩,?_⟩
  intro x hx
  change Tendsto (fun n => g n (y x)) atTop (𝓝 (f x)) ∧
    (x ∈ R → ∀ i, Tendsto (fun n => D n x i) atTop (𝓝 (d x i)))
  rcases hx with hx|hx
  · obtain ⟨h₁,h₂⟩ := l.one x hx
    constructor
    · simpa [g,h₁] using l.limit x
    · intro hx' i
      simpa [D,h₁,h₂] using l.slope x hx' i
  obtain ⟨h₁,h₂⟩ := hu x hx
  constructor
  · have h := (l.limit x).add (h₁.const_mul (1-l.b (y x)))
    rw [show l.b (y x) * f x + (1-l.b (y x)) * f x = f x by ring] at h
    exact h
  intro hx' i
  have h := (l.slope x hx' i).add ((h₁.const_mul (-(l.db x i))).add
    ((h₂ hx' i).const_mul (1-l.b (y x))))
  rw [show l.db x i * f x + l.b (y x) * d x i +
      (-(l.db x i)*f x + (1-l.b (y x))*d x i) = d x i by ring] at h
  exact h

theorem finite [TopologicalSpace X] [CompactSpace X] (hr : ∀ x i, r x i 0 = y x)
    (hz : smooth (fun _ => 0))
    (ha : ∀ a b c, smooth a → smooth b → smooth c →
      smooth (fun z => a z + (1-b z) * c z))
    (hl : ∀ x : X, ∃ U ∈ 𝓝 x, Nonempty (Local smooth y r f d R U)) :
    ∃ v : Sequence smooth y r, Matches v f d R univ := by
  classical
  choose W hw h using hl
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (W x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hw x)⟩)
  have aux (s : Finset X) : ∃ v : Sequence smooth y r, Matches v f d R (⋃ x ∈ s, W x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨fun _ _ => 0,fun _ _ _ => 0,fun _ => hz,fun _ _ _ => hasDerivAt_const _ _,
        0,le_rfl,by simp⟩,?_⟩
      simp [Matches]
    | @insert x s _ ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨l⟩ := h x
      rw [Finset.set_biUnion_insert]
      exact combine hr ha l u hu
  obtain ⟨v,hv⟩ := aux I
  refine ⟨v,fun x hx => hv x ?_⟩
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hI hx)
  exact mem_iUnion₂.mpr ⟨z,hz,interior_subset hx'⟩
end BoundaryArea.Patch
end
