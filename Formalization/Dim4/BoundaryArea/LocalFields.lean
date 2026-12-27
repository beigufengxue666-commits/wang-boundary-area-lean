import BoundaryArea.GluedLimit
import BoundaryArea.LocalSmoothing
import BoundaryArea.Scan

/-! 固定极点。正则点由实际端点射线参数化。通过有限张图的逐点计算获得
正则集上的散度收敛，进而得到面积比较使用的弱积分输入。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] {ι P : Type*} [TopologicalSpace P]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}
    {s : Scan P c e C b p} {L δ : ℝ}
open Weak

structure LocalFields (s : Scan P c e C b p) (L δ : ℝ) where
  J : ℕ → I.boundary M → Jet
  W : I.boundary M → Coeff 3
  K : ℝ
  hK : 0 ≤ K
  hW : ∀ x, W x ⬝ᵥ W x ≤ 1
  estimates : ∀ᶠ j in atTop,
    (∀ x, δ/2 ≤ dist x p → dist x p ≤ L * (J j x).b ∧ Upper (J j x).H K) ∧
    Continuous (flux p δ W (J j)) ∧
    LocalDivergence (fun x => truncated p δ (J j) x + flux p δ W (J j) x)
  computation : ∀ u, (s.D u).det ≠ 0 → δ/2 ≤ dist (s.X u) p →
    ∃ (a : ℝ) (z : Shot s.flow (s.X u) u (C (s.X u)) (s.D u) (b (p,s.X u))
      (s.d (s.X u)) a), Nonempty (Assembly (fun j => J j (s.X u)) z.data.intrinsic)

theorem LocalFields.family [Countable ι] [T2Space P] (q : LocalFields s L δ) :
    Nonempty (Family p L δ s.d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 q.estimates
  have he := fun j => hN (j+N) (Nat.le_add_left _ _)
  refine ⟨⟨fun j => q.J (j+N),q.W,q.K,q.hK,q.hW,
    fun j x hx => ((he j).1 x hx).1,fun j x hx => ((he j).1 x hx).2,
    fun j => (he j).2.1,fun j => (he j).2.2,?_⟩⟩
  filter_upwards [s.slices.full (by norm_num)] with x hx hr
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨a,z,⟨T⟩⟩ := q.computation u hu hr
  have h := T.limit z.positive
  rw [z.data.intrinsic_div z.positive] at h
  exact h.comp (tendsto_add_atTop_nat N)

def Prepared (s : Scan P c e C b p) : Prop :=
  (∃ Q : I.boundary M → Space 3, MetricVolume.OrthogonalChart Q p) ∧
  ∃ L > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), Nonempty (LocalFields s L δ)

theorem Prepared.approx [Countable ι] [T2Space P] (h : Prepared s) :
    LocalApprox p s.d := by
  obtain ⟨hp,L,hL,hf⟩ := h
  refine ⟨hp,L,hL,?_⟩
  filter_upwards [hf] with δ hδ
  obtain ⟨q⟩ := hδ
  exact q.family

end BoundaryArea.Four
