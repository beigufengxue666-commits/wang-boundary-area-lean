import BoundaryArea.BoundaryFlow
import BoundaryArea.TransverseExpand

/-! 从给定单位向量出发，补全横向基，并推至边界图上的延拓度量。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Submodule
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four

theorem complete_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hu : ‖v‖ = 1)
    (hd : Module.finrank ℝ E = 3 + 1) :
    ∃ e : Fin 3 → E, Orthonormal ℝ (Fin.cons v e : Fin 4 → E) := by
  haveI : Fact (Module.finrank ℝ E = 3 + 1) := ⟨hd⟩
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let b : OrthonormalBasis (Fin 3) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 3 hn
  refine ⟨fun i => b i,orthonormal_iff_ite.mpr ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [real_inner_self_eq_norm_sq,hu]
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero j),if_false]
    exact mem_orthogonal_singleton_iff_inner_right.mp (b j).property
  · rename_i i
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_false]
    exact mem_orthogonal_singleton_iff_inner_left.mp (b i).property
  · rename_i i j
    simp only [Fin.cons_succ,Fin.succ_inj]
    exact orthonormal_iff_ite.mp b.orthonormal i j

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]

theorem chart_frame {p : M} {w : TangentSpace (𝓡∂ 4) p} (hu : ‖w‖ = 1)
    {G : Space 4 → Form (Space 4)} (he : EqOn G (metricIn (𝓡∂ 4) p) (range (𝓡∂ 4))) :
    ∃ e : Fin 3 → Space 4, Ortho (G (extChartAt (𝓡∂ 4) p p)) (Fin.cons (coframe (𝓡∂ 4) p w) e) := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) p) :=
    FiniteDimensional.of_injective (coframe (𝓡∂ 4) p).toLinearEquiv.toLinearMap (coframe (𝓡∂ 4) p).injective
  obtain ⟨b,hb⟩ := complete_direction hu (Height.tangent_dim (𝓡∂ 4) p)
  let T := coframe (𝓡∂ 4) p
  have eq (i : Fin 4) : (Fin.cons (T w) (fun j => T (b j)) : Fin 4 → Space 4) i =
      T ((Fin.cons w b : Fin 4 → TangentSpace (𝓡∂ 4) p) i) := by
    cases i using Fin.cases <;> simp
  refine ⟨fun j => T (b j),?_⟩
  intro i j
  rw [he (show extChartAt (𝓡∂ 4) p p ∈ range (𝓡∂ 4) from mem_range_self _),eq,eq]
  unfold T
  rw [metric_center]
  exact orthonormal_iff_ite.mp hb i j

end BoundaryArea.LC
