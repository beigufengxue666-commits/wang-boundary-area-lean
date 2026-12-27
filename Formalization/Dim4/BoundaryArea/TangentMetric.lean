import BoundaryArea.Koszul
import BoundaryArea.Ricci

/-! 直接从 Mathlib 切丛的黎曼内积取出首选坐标图中的度量。
I 的像可以有边界。切向量由同一张图的切丛平凡化表示。 -/
noncomputable section
open Manifold Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

abbrev trivAt (p : M) := trivializationAt E (fun x : M => TangentSpace I x) p

def coframe (p : M) : TangentSpace I p ≃L[ℝ] E :=
  (trivAt I p).continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt _ _ _)

def liftAt (p y : M) : E →L[ℝ] TangentSpace I y := (trivAt I p).symmL ℝ y

theorem lift_coframe (p : M) (v : TangentSpace I p) :
    liftAt I p p (coframe I p v) = v :=
  (coframe I p).symm_apply_apply v

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

def metricAtPoint (p y : M) : Form E :=
  let L := liftAt I p y
  let G : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := innerSL ℝ
  (L.precomp ℝ).comp (G.comp L)

theorem metricAtPoint_apply (p y : M) (u v : E) :
    metricAtPoint I p y u v = inner ℝ (liftAt I p y u) (liftAt I p y v) := rfl

def metricIn (p : M) (z : E) := metricAtPoint I p ((extChartAt I p).symm z)

theorem metric_center (p : M) (u v : TangentSpace I p) :
    metricIn I p (extChartAt I p p) (coframe I p u) (coframe I p v) = inner ℝ u v := by
  rw [metricIn,(extChartAt I p).left_inv (mem_extChartAt_source p),
    metricAtPoint_apply,lift_coframe,lift_coframe]

theorem metric_positive {p y : M} (hy : y ∈ (trivAt I p).baseSet) :
    Positive (metricAtPoint I p y) := by
  constructor
  · intro u v
    rw [metricAtPoint_apply,metricAtPoint_apply]
    exact real_inner_comm _ _
  · intro v hv
    have hn : liftAt I p y v ≠ 0 := by
      intro hz
      have he := (trivAt I p).continuousLinearMapAt_symmL (R:=ℝ) hy v
      change (trivAt I p).continuousLinearMapAt ℝ y (liftAt I p y v) = v at he
      rw [hz,map_zero] at he
      exact hv he.symm
    rw [metricAtPoint_apply,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)

theorem positive_in (p : M) :
    ∀ᶠ z in 𝓝[range I] (extChartAt I p p), Positive (metricIn I p z) := by
  have ht : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range (I:=I) p).le
  have hu : (trivAt I p).baseSet ∈ 𝓝 p := (trivAt I p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu)] with z hz
  exact metric_positive I hz

end BoundaryArea.LC
