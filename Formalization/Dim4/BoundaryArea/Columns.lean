import BoundaryArea.Column
import BoundaryArea.BoundarySymmetry

/-! 首选坐标图中测地线族的变分给出真正切空间中的径向矩阵。 -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Manifold Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.Four
open Intrinsic LC Radial
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {p : M} {J : ℝ → Mat 3} {t : ℝ} {K : Mat 3}

theorem represents_of_column (hp : p ∈ I.interior M) {j : Fin 3}
    (h : Column (metricIn I p) (extChartAt I p p) J K t j) :
    (ofMetric I M).represents p K := by
  obtain ⟨c,e,hx,ho,_,_,_,_,hk⟩ := h
  let b : Fin 4 → Space 4 := Fin.cons (partialD timeDir c (0,t)) (fun i => e i (0,t))
  let a := fun i => (coframe I p).symm (b i)
  have he (i : Fin 4) : coframe I p (a i) = b i := (coframe I p).apply_symm_apply _
  refine ⟨a,orthonormal_iff_ite.mpr ?_,?_⟩
  · intro i l
    rw [← metric_center I p,he,he]
    exact ho i l
  · intro i l
    change K i l = inner ℝ (operator I p (a 0) (a l.succ)) (a i.succ)
    rw [← metric_center I p,operator_eq,he,he,he]
    have hn : range I ∈ 𝓝 (extChartAt I p p) := mem_interior_iff_mem_nhds.mp hp
    have hb (w : Space 4) : coframe I p (liftAt I p p w) = w := (coframe I p).apply_symm_apply w
    rw [hb,curvatureOn_eq hn,hk,hx]
    simp only [sectionMatrix,tensor,b,Fin.cons_zero,Fin.cons_succ]

variable [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)]
    {L : ℝ} {r : ℝ → M}

structure Columns (I : ModelWithCorners ℝ (Space 4) H) {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] (r : ℝ → M) (L : ℝ) where
  length : 0 < L
  J : ℝ → Mat 3
  V : ℝ → Mat 3
  W : ℝ → Mat 3
  Z : ℝ → Mat 3
  K : ℝ → Mat 3
  dJ : ∀ s, MD J (V s) s
  dV : ∀ s, MD V (W s) s
  dW : ∀ s, MD W (Z s) s
  cZ : ∀ i j, Continuous (fun s => Z s i j)
  cK : ∀ i j, ContinuousOn (fun s => K s i j) (Icc 0 L)
  zero : J 0 = 0
  speed : V 0 = 1
  inside : ∀ t ∈ Ioo 0 L, r t ∈ I.interior M
  family : ∀ t ∈ Ioo 0 L, ∀ j : Fin 3,
    Column (metricIn I (r t)) (extChartAt I (r t) (r t)) J (K t) t j

namespace Columns
variable (d : Columns I r L)

omit [IsContMDiffRiemannianBundle I 2 (Space 4) (fun x : M => TangentSpace I x)] in
theorem represents (ht : t ∈ Ioo 0 L) : (ofMetric I M).represents (r t) (d.K t) :=
  represents_of_column (d.inside t ht) (d.family t ht 0)

theorem symmetry (ht : t ∈ Icc 0 L) : (d.K t)ᵀ = d.K t := by
  ext i j
  have hd : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo d.length.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine tendsto_nhds_unique_of_eventuallyEq
    ((d.cK j i t ht).mono Ioo_subset_Icc_self) ((d.cK i j t ht).mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact congrFun (congrFun (matrix_sym (d.represents hs)) i) j

theorem equation (ht : t ∈ Icc 0 L) : d.W t = -(d.K t * d.J t) := by
  ext i j
  have hd : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo d.length.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  have hc : ContinuousWithinAt (fun s => -(d.K s * d.J s) i j) (Icc 0 L) t := by
    have h₀ (l : Fin 3) := (d.cK i l t ht).mul (d.dJ t l j).continuousAt.continuousWithinAt
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    exact (((h₀ 0).add (h₀ 1)).add (h₀ 2)).neg
  refine tendsto_nhds_unique_of_eventuallyEq
    ((d.dW t i j).continuousAt.continuousWithinAt (s:=Ioo 0 L)) (hc.mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((d.family s hs j).equation (interiorMetric I (d.inside s hs)) d.dJ (d.dV s) i).1

def variation : Variation 3 L where
  J := d.J
  V := d.V
  W := d.W
  Z := d.Z
  K := d.K
  dJ := d.dJ
  dV := d.dV
  dW := d.dW
  cZ := d.cZ
  cK := d.cK
  zero := d.zero
  speed := d.speed
  ode := fun _ hs => d.equation hs
  symm := fun _ hs => d.symmetry hs

end Columns
end BoundaryArea.Four
