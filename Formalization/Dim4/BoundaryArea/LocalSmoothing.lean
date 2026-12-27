import BoundaryArea.FieldSequence

/-! 选取小尺度，证明局部近似给出两次 Fatou 所需的全部控制量。
局部输入不含积分等式、环带体积、截断误差、全局散度上界。 -/
noncomputable section
open Set Metric Filter Topology MeasureTheory
namespace BoundaryArea.Weak
open Intrinsic MetricVolume
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {p : S} {d : S → ℝ}

def LocalApprox (p : S) (d : S → ℝ) : Prop :=
  (∃ P : S → Space 3, OrthogonalChart P p) ∧
  ∃ L > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), Nonempty (Family p L δ d)

theorem LocalApprox.smoothing [CompactSpace S] [IsFiniteMeasure (area S)]
    (h : LocalApprox p d) : Nonempty (Smoothing (area S) 3 d) := by
  obtain ⟨⟨P,hP⟩,L,hL,hf⟩ := h
  obtain ⟨B,δ,ht,hδ⟩ := choose_radii hP hf
  obtain ⟨A,ha,hA⟩ := cut_bound
  let f : ∀ n, Family p L (δ n) d := fun n => Classical.choice (hδ n).2.2
  have hpos : ∀ n, 0 < δ n := fun n => (hδ n).1
  have hi (n j : ℕ) : Integrable (flux p (δ n) (f n).W ((f n).J j)) (area S) :=
    ((f n).cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨{
    δ := δ
    cut := fun n x => cut (δ n) (dist x p)
    ann := fun n => ball p (2*δ n)
    U := fun n j => truncated p (δ n) ((f n).J j)
    flux := fun n j => flux p (δ n) (f n).W ((f n).J j)
    K := fun n _ => Jet.major (f n).K (δ n/(2*L))
    C := A*L
    B := B
    pos := hpos
    shrink := ht
    cut_unit := fun _ => Eventually.of_forall fun _ => cut_unit _ _
    exhaust := exhaust p hpos ht
    nonneg := mul_nonneg ha hL.le
    volume := fun n => (hδ n).2.1
    measurable := fun _ => measurableSet_ball
    smooth_int := ?_
    flux_int := hi
    stokes := fun n j => ((f n).coords j).stokes
    flux_bound := fun n j => Eventually.of_forall ((f n).flux_estimate ha hA hL (hpos n) j)
    major_int := fun _ => integrable_const _
    smooth_bound := fun n j => Eventually.of_forall ((f n).majorant hL (hpos n) j)
    regular := fun n => (f n).convergence (hpos n)
  }⟩
  intro n j
  refine (((f n).coords j).integrable.sub (hi n j)).congr (Eventually.of_forall fun x => ?_)
  exact add_sub_cancel_right _ _

end BoundaryArea.Weak
