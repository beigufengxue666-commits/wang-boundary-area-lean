import BoundaryArea.Parametrization
import Mathlib.Geometry.Manifold.Instances.Real

/-! 四维半空间的壁面坐标与紧度量空间的有限参数覆盖。 -/
noncomputable section
open Set Filter Topology Manifold
open scoped NNReal Manifold
namespace BoundaryArea.Intrinsic

def wallL : Space 3 →ₗ[ℝ] Space 4 where
  toFun u := WithLp.toLp 2 (Fin.cons (α:=fun _ => ℝ) 0 (fun i => u i))
  map_add' := by
    intro u v
    ext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro a u
    ext i
    cases i using Fin.cases <;> simp

def wall := wallL.toContinuousLinearMap

def projectL : Space 4 →ₗ[ℝ] Space 3 where
  toFun u := WithLp.toLp 2 (fun i : Fin 3 => u i.succ)
  map_add' := by intro u v; ext i; simp
  map_smul' := by intro r u; ext i; simp

def projectWall := projectL.toContinuousLinearMap

theorem wall_zero (u : Space 3) : wall u 0 = 0 := rfl

theorem wall_range (u : Space 3) : wall u ∈ range (𝓡∂ 4) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (wall_zero u).ge

theorem wall_project {v : Space 4} (h : v 0 = 0) : wall (projectWall v) = v := by
  ext i
  cases i using Fin.cases
  · exact h.symm
  · rfl

theorem finite_patches {S : Type*} [MetricSpace S] [CompactSpace S] {m : ℕ}
    (h : ∀ x : S, ∃ (U : Set (Space m)) (j : Space m → S) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ Bornology.IsBounded U ∧ j '' U ∈ 𝓝 x) :
    ∃ n : ℕ, Nonempty (Parametrization S m (Fin n)) := by
  choose U j K hl ho hb hn using h
  have hc : (univ : Set S) ⊆ ⋃ x, interior (j x '' U x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hn x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  let e := (Fintype.equivFin (↥s)).symm
  refine ⟨_,⟨⟨fun i => U (e i),fun i => j (e i),fun i => K (e i),fun i => hl (e i),
    fun i => ho (e i),fun i => hb (e i),?_⟩⟩⟩
  intro x
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  exact ⟨i,by dsimp only; rw [hi]; exact mem_interior_iff_mem_nhds.mp hh⟩

end BoundaryArea.Intrinsic
