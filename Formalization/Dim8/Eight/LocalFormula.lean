import Eight.Problem
attribute [local irreducible] Matrix.detRowAlternating

/-! ## Localize -/
/-! 有限个局部检验可合并为常数检验。 -/
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff
namespace BoundaryArea.Eight.Problem
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 ∞ M]
local notation "Sm" => ContMDiff I8 𝓘(ℝ,ℝ) ∞

def LocalTest (P : (M → ℝ) → Prop) : Prop :=
  ∀ q : M, ∃ U ∈ 𝓝 q, ∀ a : M → ℝ, Sm a → tsupport a ⊆ U → P a

theorem local_to_one [CompactSpace M] {P : (M → ℝ) → Prop} (h : LocalTest P)
    (h₀ : P (fun _ => 0))
    (ha : ∀ a b : M → ℝ, Sm a → Sm b → P a → P b → P (fun z => a z + b z)) :
    P (fun _ => 1) := by
  classical
  have ht (q : M) : ∃ b : M → ℝ, Sm b ∧ (b =ᶠ[𝓝 q] fun _ => 1) ∧
      ∀ v : M → ℝ, Sm v → P (fun y => b y * (1-v y)) := by
    obtain ⟨U,hU,hu⟩ := h q
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I8) q).mem_iff.mp hU
    refine ⟨b,b.contMDiff,b.eventuallyEq_one,fun v hv => hu _
      (b.contMDiff.mul (contMDiff_const.sub hv)) ?_⟩
    apply Subset.trans _ hb
    apply closure_mono
    intro y hy
    exact fun h' => hy (by simp [h'])
  choose b hb he hp using ht
  let W := fun q => {y | b q y = 1}
  have hw (q) : W q ∈ 𝓝 q := he q
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun q => interior (W q))
    (fun _ => isOpen_interior) (fun q _ => mem_iUnion.mpr ⟨q,mem_interior_iff_mem_nhds.mpr (hw q)⟩)
  have aux (I : Finset M) : ∃ v : M → ℝ, Sm v ∧ P v ∧ ∀ x ∈ ⋃ q ∈ I, W q, v x = 1 := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,contMDiff_const,h₀,by simp⟩
    | @insert q I _ ih =>
      obtain ⟨v,hv,hp',ht'⟩ := ih
      have hb' := (hb q).mul (contMDiff_const (c:=(1:ℝ)) |>.sub hv)
      refine ⟨_,hv.add hb',ha _ _ hv hb' hp' (hp q v hv),?_⟩
      rw [Finset.set_biUnion_insert]
      intro x hx
      change v x + b q x * (1 - v x) = 1
      rcases hx with hx|hx
      · rw [show b q x = 1 from hx]; ring
      · rw [ht' x hx]; ring
  obtain ⟨v,_,hv,ht'⟩ := aux s
  have heq : v = fun _ => 1 := by
    funext x
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ht' x (mem_iUnion₂.mpr ⟨q,hq,interior_subset hx⟩)
  rwa [heq] at hv

end BoundaryArea.Eight.Problem
end

/-! ## TestParts -/
/-! 固定中心图中的检验导数。对任一紧支撑检验函数，分别测试体内和边界散度。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance testPartsTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

local notation "Sm" => ContMDiff I8 𝓘(ℝ,ℝ) ∞
variable {X : Type*} [MeasurableSpace X]
variable [IsManifold I8 ∞ M]

def term (y : X → M) (D : X → ℝ) (V : X → E) (a : M → ℝ) (x : X) :=
  a (y x) * D x + fderivWithin ℝ (rep a (y x)) S (φ (y x) (y x)) (V x)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [MeasurableSpace X] in
theorem term_const (y : X → M) (D : X → ℝ) (V : X → E) (r : ℝ) :
    term y D V (fun _ => r) = fun x => r * D x := by
  funext z
  have h := (hasFDerivWithinAt_const r (φ (y z) (y z)) S (𝕜:=ℝ)).fderivWithin
    ((I8).uniqueDiffOn _ (mem_range_self _))
  unfold term rep
  simp only [Function.comp_def,h,ContinuousLinearMap.zero_apply,add_zero]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 ∞ M] [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [MeasurableSpace X] in
theorem term_add (y : X → M) (D : X → ℝ) (V : X → E) {a b : M → ℝ}
    (ha : Sm a) (hb : Sm b) :
    term y D V (fun x => a x + b x) = term y D V a + term y D V b := by
  funext z
  have hD (w : M → ℝ) (hw : Sm w) : DifferentiableWithinAt ℝ (rep w (y z)) S (φ (y z) (y z)) := by
    have hc : ContDiffWithinAt ℝ 1 (rep w (y z)) S (φ (y z) (y z)) :=
      (contMDiffAt_iff.mp ((hw.of_le (show 1 ≤ ∞ from ENat.LEInfty.out)) (y z))).2
    exact hc.differentiableWithinAt le_rfl
  have he := ((hD a ha).hasFDerivWithinAt.add (hD b hb).hasFDerivWithinAt).fderivWithin
    ((I8).uniqueDiffOn _ (mem_range_self _))
  have hr : rep (fun z => a z+b z) (y z) = rep a (y z) + rep b (y z) := rfl
  rw [Pi.add_apply,term,term,term,hr,he,ContinuousLinearMap.add_apply]
  ring

variable [MeasurableSpace M] [BorelSpace M]

def Test (μ : Measure X) (y : X → M) (D : X → ℝ) (V : X → E)
    (N : ((I8).boundary M) → ℝ) (a : M → ℝ) : Prop :=
  Integrable (term y D V a) μ ∧ Integrable (fun x : ((I8).boundary M) => a (x:M)*N x) (surface ((I8).boundary M)) ∧
    (∫ x, term y D V a x ∂μ) = ∫ x : ((I8).boundary M), a (x:M)*N x ∂(surface ((I8).boundary M))

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem test_integral [CompactSpace M] {μ : Measure X} {y : X → M} {D : X → ℝ} {V : X → E}
    {N : ((I8).boundary M) → ℝ} (h : LocalTest (Test μ y D V N)) :
    Integrable D μ ∧ Integrable N (surface ((I8).boundary M)) ∧ (∫ x, D x ∂μ) = ∫ x, N x ∂(surface ((I8).boundary M)) := by
  have h₀ : Test μ y D V N (fun _ => 0) := by
    simp [Test,term_const]
  have h₁ : Test μ y D V N (fun _ => 1) := by
    refine local_to_one h h₀ ?_
    rintro a b ha hb ⟨hi,hj,hk⟩ ⟨hl,hm,hn⟩
    have he : (fun x : ((I8).boundary M) => (a (x:M)+b (x:M))*N x) =
        (fun x : ((I8).boundary M) => a (x:M)*N x) + (fun x : ((I8).boundary M) => b (x:M)*N x) := by
      funext x; exact add_mul _ _ _
    unfold Test
    rw [term_add y D V ha hb,he]
    refine ⟨hi.add hl,hj.add hm,?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hi hl, integral_add' hj hm,hk,hn]
  simpa only [Test,term_const,one_mul] using h₁

def gradCenter (u : Potential M) (x : M) := grad (metricIn I8 x) (rep u.val x) (φ x x)
def bulkCenter (u : Potential M) (x : M) :=
  let g := metricIn I8 x
  current coord (gamma g) (grad g (rep u.val x)) (φ x x)

variable (hc : (height8.boundaryForm M).lower 1)

def sideCenter (u : Potential M) (x : ((I8).boundary M)) :=
  let g := wallG hc x
  side g (outer g height8.h) (grad g (u.ext x)) (φ (x:M) (x:M))

def LocalParts (μ : Measure M) : Prop :=
  ∀ u : Potential M,
    LocalTest (Test μ id (lap u.val) (gradCenter u) (normalAt hc u)) ∧
    LocalTest (Test μ id (bulk u.val) (bulkCenter u) (outward hc u)) ∧
    LocalTest (Test (surface ((I8).boundary M)) Subtype.val (alongWall hc u) (sideCenter hc u) (fun _ => 0))

theorem by_parts_local [CompactSpace M] {μ : Measure M} (h : LocalParts hc μ) :
    ByParts hc μ := by
  intro u
  obtain ⟨h₁,h₂,h₃⟩ := h u
  obtain ⟨hi,hj,he⟩ := test_integral h₂
  obtain ⟨ht,_,hz⟩ := test_integral h₃
  rw [integral_zero] at hz
  exact ⟨⟨hi,hj,ht,he,hz⟩,(test_integral h₁).2.2⟩

end Problem

end BoundaryArea.Eight
end
