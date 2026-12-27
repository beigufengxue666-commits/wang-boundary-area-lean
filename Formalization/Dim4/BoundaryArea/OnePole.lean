import BoundaryArea.HalfArea
import BoundaryArea.Single

/-! 单极点法的取等情形。不要求极点到射线图、Jacobi 标架、散度或截断序列联合可测。
只有半弦长和角余弦在交换积分时使用联合可测性。 -/
noncomputable section
open MeasureTheory Set Filter Metric Topology
namespace BoundaryArea
open Radial Rigidity Angle

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} {t b : S × S → ℝ} {a : U → ℝ} {m : ℕ}

def sectionAt (t : S × S → ℝ) (p : S) (x : S) := t (p,x)

theorem select_pole [Nonempty S] [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (ht : Measurable t) (hb : Measurable b) (hs : ∀ x, t x.swap = t x)
    (r : ∀ p : S, Rays σ μ m (sectionAt t p) (sectionAt b p))
    (hσ : 0 < 2*σ.real univ)
    (ha : ∀ p, ∀ᵐ u ∂σ, (r p).J u ≠ 0 → b ((r p).X u,p) = a u)
    {g : ℝ → ℝ} {k : ℝ} {C : S → Mat m}
    (h : ∀ p, SingleResult (r p) g k C (2*σ.real univ)) :
    μ.real univ ≤ 2*σ.real univ ∧ (μ.real univ = 2*σ.real univ →
      ∃ p, ∀ᵐ u ∂σ, (r p).Full u ∧ t (p,(r p).X u) = a u) := by
  obtain ⟨z⟩ := ‹Nonempty S›
  refine ⟨(h z).2.2.1,?_⟩
  intro he
  haveI : NeZero μ := ⟨by
    intro h₀
    have hp := hσ.trans_eq he.symm
    rw [h₀] at hp
    simp at hp⟩
  have htb : ∀ᵐ z ∂μ.prod μ, t z = b z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ht hb)).mpr
    exact Eventually.of_forall fun p => ((h p).2.2.2 he).1.mono fun _ hx => hx.1
  obtain ⟨p,hp⟩ := (Measure.ae_ae_of_ae_prod (Two.ae_swap htb)).exists
  refine ⟨p,?_⟩
  have hx : ∀ᵐ x ∂μ, t (p,x) = b (x,p) :=
    hp.mono fun x h₁ => (hs (p,x)).symm.trans h₁
  have hm : MeasurableSet {x | t (p,x) = b (x,p)} :=
    measurableSet_eq_fun (r p).mt (hb.comp (measurable_id.prodMk measurable_const))
  have hu := ((r p).ae_iff (p := fun x => t (p,x) = b (x,p)) hm).mp hx
  filter_upwards [hu,ha p,((h p).2.2.2 he).2] with u h₁ h₂ hr
  have hj : (r p).J u ≠ 0 := by
    rw [hr.1.2.2.2.1]
    exact (pow_pos (mul_pos (by norm_num) hr.1.1) _).ne'
  exact ⟨hr.1,(h₁ hr.1.2.2.1).trans (h₂ hj)⟩

namespace Rigidity.Fan
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace Y]
    (f : Fan E Y)

theorem all_good (dir : U → E) (hs : Supports σ dir f.c) (hall : ∀ᵐ u ∂σ, f.Good (dir u)) :
    f.CompleteRays := by
  intro θ hθ hi
  by_contra hn
  have hopen := f.good_closed.isOpen_compl
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hopen θ hn
  have hz : σ {u | dist θ (dir u) < ε} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hall)
    intro u hu hg
    exact hsub (show dir u ∈ ball θ ε by rw [mem_ball,dist_comm]; exact hu) hg
  exact (hs θ hθ hi ε hε).ne' hz

end Rigidity.Fan
end BoundaryArea
