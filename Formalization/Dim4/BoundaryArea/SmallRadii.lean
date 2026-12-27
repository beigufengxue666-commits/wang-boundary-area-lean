import BoundaryArea.Cutoff
import BoundaryArea.CoordinateFlux

/-! 抽取既在近极点图内又满足局部构造所需条件的一列尺度。
截断梯度的全局上界与环带的三次体积上界已独立证明。 -/
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace BoundaryArea.Weak
open MetricVolume Intrinsic

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {p : S}

theorem choose_radii {P : S → Space 3} (h : OrthogonalChart P p) {Q : ℝ → Prop}
    (hq : ∀ᶠ δ in 𝓝[>] (0:ℝ), Q δ) :
    ∃ (B : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ n, 0 < δ n ∧ (area S).real (ball p (2*δ n)) ≤ B*(δ n)^3 ∧ Q (δ n) := by
  obtain ⟨B,hB⟩ := growth h
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show (0:ℝ)<1/((n:ℝ)+1) by positivity)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (hB.and hq))
  refine ⟨B,fun n => 1/(((n+N:ℕ):ℝ)+1),?_,?_⟩
  · exact (tendsto_nhdsWithin_iff.mp ht).1.comp (tendsto_add_atTop_nat N)
  · intro n
    exact ⟨by positivity,hN (n+N) (Nat.le_add_left N n)⟩

theorem LocalDivergence.integrable {d : S → ℝ} (h : LocalDivergence d) :
    Integrable d (area S) := by
  obtain ⟨N,q,hq⟩ := h
  exact (integrable_finset_sum _ (fun i _ => (q i).integrable)).congr
    (EventuallyEq.symm hq)

end BoundaryArea.Weak
