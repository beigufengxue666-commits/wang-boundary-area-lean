import BoundaryArea.InteriorIndex

/-! 从内部闭区间逼近整条最短弦，保持折点场值不变。证明指标型非负和开弦无共轭点。 -/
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

def tiltField (X : Radial.Field m) (s : ℝ) (u : Coeff m) : Radial.Field m where
  y := fun t => X.y t - (t-s) • u
  dy := fun t => X.dy t - u
  diff t := by
    simpa only [one_smul] using (X.diff t).fun_sub (((hasDerivAt_id' t).sub_const s).smul_const u)
  cont := X.cont.sub continuous_const

def adjust (X : Radial.Field m) (s a : ℝ) := tiltField X s ((a-s)⁻¹ • X.y a)

theorem adjust_at (X : Radial.Field m) {s a : ℝ} (ha : a ≠ s) :
    (adjust X s a).y a = 0 := by
  simp only [adjust,tiltField,smul_inv_smul₀ (sub_ne_zero.mpr ha),sub_self]

theorem adjust_center (X : Radial.Field m) (s a : ℝ) : (adjust X s a).y s = X.y s := by
  simp [adjust,tiltField]

theorem adjust_eq (X : Radial.Field m) {a : ℝ} (s : ℝ) (ha : X.y a = 0) :
    adjust X s a = X := by
  simp [adjust,tiltField,ha]

def tiltFieldTerm (v : Variation m L) (X : Radial.Field m) (s : ℝ) (u : Coeff m) (t : ℝ) :=
  let Y := tiltField X s u
  v.squareTerm (max 0 (min t L)) (Y.y t) (Y.dy t)

theorem tiltField_continuous (v : Variation m L) (hl : 0 ≤ L) (X : Radial.Field m) (s : ℝ) :
    Continuous (Function.uncurry (tiltFieldTerm v X s)) := by
  let y := fun p : Coeff m × ℝ => X.y p.2 - (p.2-s) • p.1
  let z := fun p : Coeff m × ℝ => X.dy p.2 - p.1
  let c := fun p : Coeff m × ℝ => max 0 (min p.2 L)
  have hc : Continuous c := by unfold c; fun_prop
  have hx : Continuous X.y := continuous_iff_continuousAt.mpr fun t => (X.diff t).continuousAt
  have hy : Continuous y := (hx.comp continuous_snd).sub
    ((continuous_snd.sub continuous_const).smul continuous_fst)
  have hz : Continuous z := (X.cont.comp continuous_snd).sub continuous_fst
  have hk (i j) : Continuous (fun p => v.K (c p) i j) :=
    (v.cK i j).comp_continuous hc (fun _ => ⟨le_max_left _ _,max_le hl (min_le_right _ _)⟩)
  have hw : Continuous (fun p => v.K (c p) *ᵥ y p) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ fun j _ => (hk i j).mul ((continuous_apply j).comp hy)
  change Continuous (fun p => z p ⬝ᵥ z p - (v.K (c p) *ᵥ y p) ⬝ᵥ y p)
  simp only [dotProduct]
  fun_prop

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

theorem adjust_cont (v : Variation m L) (X : Radial.Field m) {s a : ℝ}
    (hs : s ∈ Icc 0 L) (ha : a ∈ Icc 0 L) (he : a ≠ s) :
    ContinuousWithinAt (fun r => v.index s r (adjust X s r) (adjust X s r)) (Icc 0 L) a := by
  let U := fun r => (r-s)⁻¹ • X.y r
  have hu : ContinuousAt U a :=
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr he)).smul (X.diff a).continuousAt
  have hf := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=s) (μ:=volume) (tiltField_continuous v (hs.1.trans hs.2) X s)
  have hh := hf.continuousAt.comp (hu.prodMk_nhds continuousAt_id)
  apply hh.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply intervalIntegral.integral_congr
    intro t ht
    have h := uIcc_subset_Icc hs hr ht
    simp only [tiltFieldTerm,min_eq_left h.2,max_eq_right h.1]
    rfl
  · apply intervalIntegral.integral_congr
    intro t ht
    have h := uIcc_subset_Icc hs ha ht
    simp only [tiltFieldTerm,min_eq_left h.2,max_eq_right h.1]
    rfl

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

theorem endpoint_index (v : Variation m L) {s : ℝ} (hs : s ∈ Ioo 0 L)
    (X Y : Radial.Field m) (hx : X.y 0 = 0) (hy : Y.y L = 0) (hc : X.y s = Y.y s)
    (h : ∀ a b, 0 < a → a ≤ s → s ≤ b → b < L → ∀ U W : Radial.Field m,
      U.y a = 0 → W.y b = 0 → U.y s = W.y s → 0 ≤ v.index a s U U + v.index s b W W) :
    0 ≤ v.index 0 s X X + v.index s L Y Y := by
  have hl := hs.1.trans hs.2
  let S := Icc 0 L
  have h₁ := adjust_cont v X (Ioo_subset_Icc_self hs) (left_mem_Icc.mpr hl.le) hs.1.ne
  have h₂ := adjust_cont v Y (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hl.le) hs.2.ne'
  have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[S] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,Icc_mem_nhdsGT hl⟩
  have hw : Tendsto (fun r : ℝ => L-r) (𝓝[>] 0) (𝓝[S] L) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x:=L)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT hl] with t ht
      exact ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  have hh := (h₁.tendsto.comp hu).neg.add (h₂.tendsto.comp hw)
  simp only [Function.comp_apply,adjust_eq X s hx,adjust_eq Y s hy] at hh
  have hr (a) (U : Radial.Field m) : -v.index s a U U = v.index a s U U :=
    (intervalIntegral.integral_symm s a).symm
  rw [← hr]
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))] with r h'
  have h₃ := (lt_min_iff.mp h'.2).1
  have h₄ : s < L - r := by linarith [(lt_min_iff.mp h'.2).2]
  simp only [hr]
  apply h _ _ h'.1 h₃.le h₄.le (sub_lt_self _ h'.1)
  · exact adjust_at X h₃.ne
  · exact adjust_at Y h₄.ne'
  · rw [adjust_center,adjust_center,hc]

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

/-- 数值谓词 SecondAtMinimum 等价于非负性。这里的见证只是二次函数。
几何上的指标型不等式需另证。 -/
theorem minimum_iff_nonneg {q : ℝ} : SecondAtMinimum q ↔ 0 ≤ q := by
  refine ⟨SecondAtMinimum.nonneg,fun h => ?_⟩
  let f := fun x : ℝ => q * x^2 / 2
  have hf (x) : HasDerivAt f (q*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul q).div_const 2 using 1
    ring
  refine ⟨f,?_,Eventually.of_forall fun x => (hf x).differentiableAt,?_⟩
  · apply Eventually.of_forall
    intro x
    change f 0 ≤ f x
    simp only [f,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div]
    positivity
  · rw [show deriv f = _ from funext fun x => (hf x).deriv]
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul q

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance indexMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b s : ℝ}

theorem index_nonnegative (hc : (height4.boundaryForm M).lower 1)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field 3)
    (hx : X.y 0 = 0) (hy : Y.y L = 0) (he : X.y s = Y.y s) :
    0 ≤ d.v.index 0 s X X + d.v.index s L Y Y :=
  endpoint_index d.v hs X Y hx hy he
    (fun _ _ ha has hsb hb => d.interior_index hc ha has hsb hb)

theorem second (hc : (height4.boundaryForm M).lower 1) : d.v.SecondVariation := by
  intro s hs X Y hx hx' hy hy' q
  apply minimum_iff_nonneg.mpr
  have he : d.v.index 0 s (leftTest X Y q) (leftTest X Y q) +
      d.v.index s L (rightTest Y q) (rightTest Y q) =
      d.v.index 0 s X X + 2*q*d.v.index 0 s X Y + q^2*d.v.index 0 L Y Y :=
    d.v.expansion (d:=d.v.term (leftTest X Y q) (leftTest X Y q))
      (e:=d.v.term (rightTest Y q) (rightTest Y q)) hs X Y q (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← he]
  exact d.index_nonnegative hc hs _ _ (by simp [leftTest,hx,hy]) (by simp [rightTest,hy'])
    (by simp [leftTest,rightTest,hx'])

theorem no_conjugate (hc : (height4.boundaryForm M).lower 1) (ht : t ∈ Ioo 0 L) :
    (d.v.J t).det ≠ 0 := d.v.no_conjugate (d.second hc) ht

end ChordJacobi
end BoundaryArea.Four
end
