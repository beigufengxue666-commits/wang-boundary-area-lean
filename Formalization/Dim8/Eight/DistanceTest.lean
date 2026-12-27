import Eight.Endpoint

/-! 边界极点的距离平方的切向导数。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance spectralTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

open ExitCoordinates

def wallEnergy (f : M → ℝ) (x : (I8).boundary M) (e : ℝ) : Prop :=
  let φ := extChartAt I8 (x:M)
  let G := metricIn I8 (x:M) (φ (x:M))
  let S := {a | height8.h a = 0}
  ∃ (A : Space 8 →L[ℝ] ℝ) (V : Space 8),
    HasFDerivWithinAt (f ∘ φ.symm) A S (φ (x:M)) ∧
    V ∈ S ∧ (∀ a ∈ S, A a = G V a) ∧ G V V = e

def profile (p y : M) := 1 - (dist p y)^2/2

omit [IsManifold I8 3 M] [IsRiemannianManifold I8 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem profile_half (p x : (I8).boundary M) :
    profile (p:M) (x:M) = 1 - 2*half (p,x)^2 := by
  unfold profile
  rw [← Shot.length_eq]
  ring

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c

theorem profile_energy {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    wallEnergy (profile (p:M)) x (4*half (p,x)^2 * (1-cosine hc c D₀ (p,x)^2)) := by
  let φ := extChartAt I8 (x:M)
  let G := metricIn I8 (x:M) (φ (x:M))
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  let γ := fun t : ℝ => Q.F (t • (v:Space 8))
  let S := {a | height8.h a = 0}
  let l := dist (x:M) (p:M)
  have hne : p ≠ x := by
    have hu := ((first_direction_spec hc c p hx).2 _).mpr rfl
    exact fun he => hu.1.ne' (by rw [he,dist_self])
  have hv : Hits Q.toFlow v p := incoming_hits hc c x hne
  have hl : 0 < l := hv.1
  obtain ⟨B,L,hs,hd,hL,ha⟩ := polarAt_origin hc c x
  have hvel : HasDerivWithinAt (φ ∘ γ) (L v) (Icc 0 l) 0 :=
    initial_chart (A:=Q) (θ:=v) hs hd hl hv.2.1
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (φ (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  have hdif := regular_wall_diff hc c p hx
  unfold WallDiff at hdif
  let r := fun z => dist (p:M) (φ.symm z)
  let A := fderivWithin ℝ r S (φ (x:M))
  have hA : HasFDerivWithinAt r A S (φ (x:M)) := hdif.hasFDerivWithinAt
  have h₀ : γ 0 = (x:M) := by simp only [γ,zero_smul,Q.origin]
  obtain ⟨w,hw,hpos,hwA,_,heq,hdw,_⟩ :=
    d.last_direction he hg' height8.model (height8.zero_height x)
      (height_bent hc x he hm) hl (γ:=γ) hv.unit h₀ hv.2.2 A hA
  have ht : (0:ℝ) ∈ Icc 0 l := left_mem_Icc.mpr hl.le
  have heq' : (φ ∘ γ) =ᶠ[𝓝[Icc 0 l] 0] radial d.e w :=
    heq.filter_mono (nhdsWithin_mono _ Icc_subset_Ici_self)
  have hwv : w = L v := by
    have h : HasDerivWithinAt (φ ∘ γ) w (Icc 0 l) 0 :=
      hdw.hasDerivWithinAt.congr_of_eventuallyEq heq' (heq'.eq_of_nhdsWithin ht)
    exact (h.derivWithin (uniqueDiffOn_Icc hl _ ht)).symm.trans
      (hvel.derivWithin (uniqueDiffOn_Icc hl _ ht))
  have hL' (a : Space 8) (b : Space 8) : G (L a) (L b) = inner ℝ a b := hL a b
  have hfun (a : Space 8) (h : a ∈ S) : A a = -G (L v) a := by
    rw [hwA a h,hwv,he (show extChartAt I8 (x:M) (x:M) ∈ range I8 from mem_range_self _)]
  let b := inner ℝ (v:Space 8) (c:Space 8)
  let U := (v:Space 8) - b • (c:Space 8)
  have hperp : inner ℝ U (c:Space 8) = 0 := by
    rw [show U = _ - _ from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq,Angle.unit]
    unfold b
    ring
  have hU : height8.h (L U) = 0 := by
    rw [ha] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (height8.raw_ne (x:M))))
  have hpair (a : Space 8) (h : a ∈ S) : G (L U) a = G (L v) a := by
    obtain ⟨z,rfl⟩ := L.surjective a
    have hz : inner ℝ (c:Space 8) z = 0 := by
      rw [real_inner_comm,ha,show height8.h (L z) = 0 from h,mul_zero]
    rw [hL',hL',show U = _ - _ from rfl,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
  have hnorm : G (L U) (L U) = 1 - b^2 := by
    rw [hL',real_inner_self_eq_norm_sq,show U = _ - _ from rfl,
      norm_sub_sq_real,norm_smul,real_inner_smul_right,Angle.unit,Angle.unit,
      Real.norm_eq_abs]
    simp only [mul_one,sq_abs]
    unfold b
    ring
  have hp : HasDerivAt (fun t : ℝ => 1 - t^2/2) (-l) l := by
    convert ((((hasDerivAt_id' l).pow 2).div_const 2).const_sub 1) using 1
    norm_num
  have hr : l = r (φ (x:M)) := by
    change dist (x:M) (p:M) = dist (p:M) (φ.symm (φ (x:M)))
    rw [φ.left_inv (mem_extChartAt_source _),dist_comm]
  refine ⟨(-l) • A,l • L U,hp.comp_hasFDerivWithinAt_of_eq _ hA hr,?_,?_,?_⟩
  · change height8.h (l • L U) = 0
    rw [map_smul,hU,smul_zero]
  · intro a ha'
    change (-l)*A a = G (l • L U) a
    rw [hfun a ha',map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hpair a ha']
    ring
  · change G (l • L U) (l • L U) = 4*half (p,x)^2*(1-b^2)
    rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,hnorm]
    rw [show l = 2*half (p,x) from (dist_comm _ _).trans (Shot.length_eq p x).symm]
    ring

end BoundaryArea.Eight
end
