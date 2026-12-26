import BoundaryArea.InverseWeight
import BoundaryArea.Scan

/-! 在终点集的可数稠密子集上同时挑选极点。开映射把方向上的开集
送到非空开集，因而能把反向余弦的等式推广到所有有效方向。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle

def HasChart {S : Type*} [MetricSpace S] (p : S) : Prop :=
  ∃ Q : S → Space 3, MetricVolume.OrthogonalChart Q p

theorem dense_angle {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [TopologicalSpace.SeparableSpace S] {μ : Measure S} [NeZero μ]
    {b : S × S → ℝ} (hg : ∀ᵐ x ∂μ, HasChart x)
    (hb : ∀ p, HasChart p → ∀ᵐ x ∂μ, half (p,x) = b (p,x)) :
    ∃ p, HasChart p ∧ ∃ T : Set S, Dense T ∧ ∀ x ∈ T, HasChart x → half (p,x) = b (x,p) := by
  obtain ⟨T,hT,hd⟩ := TopologicalSpace.exists_countable_dense S
  have h : ∀ᵐ p ∂μ, ∀ x ∈ T, HasChart x → half (x,p) = b (x,p) := by
    apply (ae_ball_iff hT).mpr
    intro x _
    by_cases hc : HasChart x
    · exact (hb x hc).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ h => False.elim (hc h)
  obtain ⟨p,hc,hp⟩ := (hg.and h).exists
  refine ⟨p,hc,T,hd,fun x hx hq => ?_⟩
  rw [← hp x hx hq]
  simp only [half,dist_comm p x]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {ι P : Type*} [TopologicalSpace P]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem Scan.at_endpoint (s : Scan P c e C b p) (u : Dir) (hu : (s.D u).det ≠ 0) :
    HasChart (s.X u) := by
  obtain ⟨q⟩ := s.localMap.charts u hu
  exact ⟨q.Q,q.hq⟩

theorem Scan.extend_angle (s : Scan P c e C b p)
    {T : Set (I.boundary M)} (hd : Dense T) (ht : ∀ x ∈ T, HasChart x → half (p,x) = b (x,p))
    (u : Dir) (hu : (s.D u).det ≠ 0) :
    half (p,s.X u) = inner ℝ (u:Space 4) (c:Space 4) := by
  by_contra hn
  let U := {v : Dir | (s.D v).det ≠ 0} ∩
    {v | half (p,s.X v) ≠ inner ℝ (v:Space 4) (c:Space 4)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hc := s.localMap.differential.cf v hv.1
    have ha : ContinuousAt (fun z => half (p,s.X z)) v :=
      (continuousAt_const.dist hc).div_const _
    have hi : ContinuousAt (fun z : Dir => inner ℝ (z:Space 4) (c:Space 4)) v :=
      continuous_subtype_val.continuousAt.inner continuousAt_const
    have hne : {z : ℝ × ℝ | z.1 ≠ z.2} ∈ 𝓝 (half (p,s.X v),inner ℝ (v:Space 4) (c:Space 4)) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hv.2
    exact inter_mem (s.localMap.op.mem_nhds hv.1) ((ha.tendsto.prodMk_nhds hi.tendsto) hne)
  have him := s.localMap.open_image ho inter_subset_left
  have hx := him.mem_nhds (mem_image_of_mem s.X (show u ∈ U from ⟨hu,hn⟩))
  obtain ⟨_,⟨v,hv,rfl⟩,hy⟩ := (mem_closure_iff_nhds.mp (hd (s.X u))) _ hx
  exact hv.2 ((ht _ hy (s.at_endpoint v hv.1)).trans (s.shot v hv.1).1)

end BoundaryArea.Four
