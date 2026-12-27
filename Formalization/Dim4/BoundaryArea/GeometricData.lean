import BoundaryArea.Ricci
import BoundaryArea.FromCharts
import BoundaryArea.DirectArea

/-! # 四维的几何数据如何进入两个符号假设
在同一 M 上取径向曲率算子与边界张量。没有将这两个张量等同于任意度量的
Levi-Civita 曲率和真实第二基本形式的构造。见 FOUR.md。 -/
noncomputable section
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Four
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 4) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {ι P : Type*} [TopologicalSpace P]
    {e : Parametrization (I.boundary M) 3 ι} {C : I.boundary M → Mat 3}
    {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M} {R : Curvature I M}
open Weak

structure Paths (R : Curvature I M) (P : Type*) [TopologicalSpace P] (c : Dir)
    (e : Parametrization (I.boundary M) 3 ι) (C : I.boundary M → Mat 3)
    (b : I.boundary M × I.boundary M → ℝ) (p : I.boundary M) where
  flow : Polar (Space 4) p
  X : Dir → I.boundary M
  D : Dir → Mat 3
  d : I.boundary M → ℝ
  localMap : MetricVolume.RegularMap (Space 3) X (fun u => |(D u).det|) {u | (D u).det ≠ 0}
  inward : {u | (D u).det ≠ 0} ⊆ facing c
  slices : Slices P e p (X '' {u | (D u).det ≠ 0})
  reverse : ∀ u, (D u).det ≠ 0 → b (X u,p) = inner ℝ (u:Space 4) (c:Space 4)
  j : Dir → ℝ
  ray : ∀ u, (D u).det ≠ 0 →
    Ray R flow (X u) u (C (X u)) (D u) (b (p,X u)) (d (X u)) (j u)

def Paths.scan (s : Paths R P c e C b p) (hr : R.nonnegative) : Scan P c e C b p where
  flow := s.flow
  X := s.X
  D := s.D
  d := s.d
  localMap := s.localMap
  inward := s.inward
  slices := s.slices
  shot := fun u hu => ⟨s.reverse u hu,s.j u,⟨(s.ray u hu).toShot hr⟩⟩

variable [MeasurableSpace M] [BorelSpace M]

structure Regularization (s : Paths R P c e C b p) (L δ : ℝ) where
  J : ℕ → I.boundary M → Jet
  W : I.boundary M → Coeff 3
  K : ℝ
  hK : 0 ≤ K
  hW : ∀ x, W x ⬝ᵥ W x ≤ 1
  estimates : ∀ᶠ j in atTop,
    (∀ x, δ/2 ≤ dist x p → dist x p ≤ L * (J j x).b ∧ Upper (J j x).H K) ∧
    Continuous (flux p δ W (J j)) ∧
    LocalDivergence (fun x => truncated p δ (J j) x + flux p δ W (J j) x)
  computation : ∀ u, ∀ hu : (s.D u).det ≠ 0, δ/2 ≤ dist (s.X u) p →
    Nonempty (Assembly (fun j => J j (s.X u)) (s.ray u hu).data.intrinsic)

def Regularization.fields {s : Paths R P c e C b p} {L δ : ℝ} (f : Regularization s L δ)
    (hr : R.nonnegative) : LocalFields (s.scan hr) L δ where
  J := f.J
  W := f.W
  K := f.K
  hK := f.hK
  hW := f.hW
  estimates := f.estimates
  computation := fun u hu hx => ⟨s.j u,(s.ray u hu).toShot hr,f.computation u hu hx⟩

def LocalConstruction (s : Paths R P c e C b p) : Prop :=
  ∃ L > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), Nonempty (Regularization s L δ)

theorem LocalConstruction.prepared {s : Paths R P c e C b p}
    (h : LocalConstruction s) (hr : R.nonnegative) (hQ : HasChart p) : Prepared (s.scan hr) := by
  obtain ⟨L,hL,hf⟩ := h
  refine ⟨hQ,L,hL,?_⟩
  filter_upwards [hf] with δ hδ
  obtain ⟨f⟩ := hδ
  exact ⟨f.fields hr⟩

variable [Countable ι] [T2Space P] [IsRiemannianManifold I M] [IsManifold I 1 M]
    [CompactSpace M] [Nonempty (I.boundary M)]

theorem geometric4 (T : Tensor I M) (hr : R.nonnegative) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (s : ∀ p, Paths R P c e T.matrix b p) (a : ∀ p, LocalConstruction (s p)) :
    let A := (μH[(3:ℝ)] (I.boundary M)).toReal
    let ω := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    A ≤ ω ∧ (A = ω ↔ RoundAt (I.interior M) (0:Space 4) 1) :=
  direct_area4 (short_of_extension hc he) (T.convex hc) (fun p => (s p).scan hr)
    (fun p hq => ((a p).prepared hr hq).approx)

theorem geometric4_scaled (T : Tensor I M) (hr : R.nonnegative) (hc : T.lower 1)
    (he : ∀ p, ∃ ρ : Defining T p, ρ.Extension)
    (s : ∀ p, Paths R P c e T.matrix b p) (a : ∀ p, LocalConstruction (s p))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {k : ℝ} (hk : 0 < k) (i : Z ≃ M) (hi : ∀ x y, dist (i x) (i y) = k * dist x y)
    {O : Set Z} (ho : i '' O = I.interior M) :
    let A := (μH[(3:ℝ)] Oᶜ).toReal
    let ω := (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal
    k^3*A ≤ ω ∧ (k^3*A = ω ↔ RoundAt O (0:Space 4) (1/k)) := by
  have H := geometric4 T hr hc he s a
  dsimp only at H ⊢
  have hA := scale_area i hk hi 3 Oᶜ
  rw [i.image_compl,ho,ModelWithCorners.compl_interior] at hA
  have hR : RoundAt (I.interior M) (0:Space 4) 1 ↔ RoundAt O (0:Space 4) (1/k) := by
    have hj := round_scale (c:=(0:Space 4)) (O:=O) i hk hi
    rw [ho] at hj
    exact hj
  norm_num at hA
  rw [← hA,← hR]
  exact H

end BoundaryArea.Four
