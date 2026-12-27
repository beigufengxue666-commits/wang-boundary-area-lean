import BoundaryArea.SegmentLinear

/-! 分块一阶系统构造闭弦上的 Jacobi 矩阵与三阶延拓。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

abbrev Phase (m : ℕ) := Coeff m × Coeff m

def phaseLin (B : ℝ × (Fin m → Fin m → ℝ)) : Phase m →ₗ[ℝ] Phase m where
  toFun z := (B.1 • z.2, -((Matrix.of B.2) *ᵥ z.1))
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, mulVec_add, neg_add]
    rfl
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply,
      ← smul_neg, smul_comm B.1 r]
    rfl

def phaseCoeff : ℝ × (Fin m → Fin m → ℝ) →ₗ[ℝ] Phase m →L[ℝ] Phase m where
  toFun B := (phaseLin B).toContinuousLinearMap
  map_add' B C := by
    apply ContinuousLinearMap.ext
    intro z
    change ((B.1+C.1) • z.2, -((Matrix.of B.2 + Matrix.of C.2) *ᵥ z.1)) =
      (B.1 • z.2 + C.1 • z.2, -((Matrix.of B.2) *ᵥ z.1) + -((Matrix.of C.2) *ᵥ z.1))
    rw [add_smul,add_mulVec,neg_add]
  map_smul' r B := by
    apply ContinuousLinearMap.ext
    intro z
    change ((r*B.1) • z.2, -((r • Matrix.of B.2) *ᵥ z.1)) =
      (r • B.1 • z.2, r • -((Matrix.of B.2) *ᵥ z.1))
    rw [MulAction.mul_smul,smul_mulVec,smul_neg]

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem solve_phase (hl : 0 < L) {K : ℝ → Mat m}
    (hk : ∀ i j, ContDiffOn ℝ 1 (fun t => K t i j) (Icc 0 L)) :
    ∃ J V : ℝ → Mat m, J 0 = 0 ∧ V 0 = 1 ∧
      ∀ s ∈ Icc 0 L, MD J (V s) s ∧ MD V (-(K s * J s)) s := by
  choose B hB he using fun i j => extend_Icc hl (hk i j)
  let A := fun s => phaseCoeff (1, fun i j => B i j s)
  have hA : ContDiff ℝ 1 A :=
    phaseCoeff.toContinuousLinearMap.contDiff.comp
      (contDiff_const.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hB i j))
  choose Q hQ hd using fun j : Fin m =>
    linear_on_Icc hl hA (0,fun i => (1 : Mat m) i j)
  let J : ℝ → Mat m := fun s i j => (Q j s).1 i
  let V : ℝ → Mat m := fun s i j => (Q j s).2 i
  refine ⟨J,V,Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_,?_⟩
  · simp [J,hQ]
  · simp [V,hQ]
  intro s hs
  have hs' (j : Fin m) : HasDerivAt (Q j) ((Q j s).2, -(K s *ᵥ (Q j s).1)) s := by
    have h := hd j s hs
    change HasDerivAt (Q j) ((1:ℝ) • (Q j s).2,
      -((Matrix.of fun i k => B i k s) *ᵥ (Q j s).1)) s at h
    rw [one_smul,show (Matrix.of fun i k => B i k s) = K s from
      Matrix.ext fun i k => he i k hs] at h
    exact h
  constructor
  · intro i j
    have h : HasDerivAt (fun t => (Q j t).1) ((Q j s).2) s :=
      (ContinuousLinearMap.fst ℝ (Coeff m) (Coeff m)).hasFDerivAt.comp_hasDerivAt s (hs' j)
    exact hasDerivAt_pi.mp h i
  · intro i j
    have h : HasDerivAt (fun t => (Q j t).2) (-(K s *ᵥ (Q j s).1)) s :=
      (ContinuousLinearMap.snd ℝ (Coeff m) (Coeff m)).hasFDerivAt.comp_hasDerivAt s (hs' j)
    exact hasDerivAt_pi.mp h i

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem jet_Icc {J V W : ℝ → ℝ} (hl : 0 < L)
    (hJ : ∀ s ∈ Icc 0 L, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc 0 L, HasDerivAt V (W s) s)
    (hw : ContDiffOn ℝ 1 W (Icc 0 L)) :
    ∃ j v w z : ℝ → ℝ, (∀ t, HasDerivAt j (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧
      (∀ t, HasDerivAt w (z t) t) ∧ Continuous z ∧
      EqOn j J (Icc 0 L) ∧ EqOn v V (Icc 0 L) ∧ EqOn w W (Icc 0 L) := by
  obtain ⟨w,hw',ew⟩ := extend_Icc hl hw
  obtain ⟨v,hv,ev⟩ := primitive_Icc (L:=L) (f:=V) hw'.continuous (by
    intro s hs
    rw [ew hs]
    exact (hV s hs).hasDerivWithinAt)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  obtain ⟨j,hj,ej⟩ := primitive_Icc (L:=L) (f:=J) hc (by
    intro s hs
    rw [ev hs]
    exact (hJ s hs).hasDerivWithinAt)
  exact ⟨j,v,w,deriv w,hj,hv,fun t => (hw'.differentiable le_rfl t).hasDerivAt,
    hw'.continuous_deriv le_rfl,ej,ev,ew⟩

theorem smooth_pos {J V W : ℝ → ℝ} (hl : 0 < L)
    (hJ : ∀ s ∈ Icc 0 L, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc 0 L, HasDerivAt V (W s) s) :
    ContDiffOn ℝ 1 J (Icc 0 L) := by
  have hu := uniqueDiffOn_Icc hl
  refine (contDiffOn_succ_iff_derivWithin (n:=0) hu).mpr
    ⟨fun s hs => (hJ s hs).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hc : ContinuousOn V (Icc 0 L) :=
    fun s hs => (hV s hs).continuousAt.continuousWithinAt
  exact (contDiffOn_zero.mpr hc).congr fun s hs =>
    (hJ s hs).hasDerivWithinAt.derivWithin (hu s hs)

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

/-- 方程在原来的整个闭区间上成立，区间外仅作 C³ 延拓。 -/
theorem variation_of_curvature (hl : 0 < L) {K : ℝ → Mat m}
    (hk : ∀ i j, ContDiffOn ℝ 1 (fun t => K t i j) (Icc 0 L))
    (hsy : ∀ s ∈ Icc 0 L, (K s)ᵀ = K s) :
    ∃ v : Variation m L, v.K = K := by
  obtain ⟨J,V,h₀,h₁,h⟩ := solve_phase hl hk
  have hj (i j) := smooth_pos (W:=fun s => (-(K s * J s)) i j) (J:=fun s => J s i j)
    (V:=fun s => V s i j) hl (fun s hs => (h s hs).1 i j) (fun s hs => (h s hs).2 i j)
  have hw (i j) : ContDiffOn ℝ 1 (fun s => (-(K s * J s)) i j) (Icc 0 L) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    exact (ContDiffOn.sum (fun k _ => (hk i k).mul (hj k j))).neg
  choose a b c d p using fun i j => jet_Icc (J:=fun s => J s i j)
    (V:=fun s => V s i j) hl (fun s hs => (h s hs).1 i j) (fun s hs => (h s hs).2 i j) (hw i j)
  let A : ℝ → Mat m := fun s i j => a i j s
  let B : ℝ → Mat m := fun s i j => b i j s
  let C : ℝ → Mat m := fun s i j => c i j s
  let D : ℝ → Mat m := fun s i j => d i j s
  have e : EqOn A J (Icc 0 L) := fun _ hs => Matrix.ext fun i j => (p i j).2.2.2.2.1 hs
  have f : EqOn B V (Icc 0 L) := fun _ hs => Matrix.ext fun i j => (p i j).2.2.2.2.2.1 hs
  have hz : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  refine ⟨⟨A,B,C,D,K,fun t i j => (p i j).1 t,fun t i j => (p i j).2.1 t,
    fun t i j => (p i j).2.2.1 t,fun i j => (p i j).2.2.2.1,
    fun i j => (hk i j).continuousOn,(e hz).trans h₀,(f hz).trans h₁,?_,hsy⟩,rfl⟩
  intro t ht
  rw [e ht]
  exact Matrix.ext fun i j => (p i j).2.2.2.2.2.2 ht

end BoundaryArea.LC
end
