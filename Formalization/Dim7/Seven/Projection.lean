import Seven.Parallel


/-! ## SliceProjection -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 用单位球体积比较线性行列式。结合正交投影、角向 Jacobi 矩阵及横截角。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Seven Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 7 → E} {N : E} {W J : Mat 6} {a k : ℝ}

theorem det_compare {A R : Space 6 →L[ℝ] Space 6} (h : ∀ v, ‖A v‖ ≤ ‖R v‖) :
    |A.det| ≤ |R.det| := by
  let s := ball (0:Space 6) 1
  let μ := (μH[(6:ℝ)] : Measure (Space 6))
  haveI : μ.IsAddHaarMeasure := by
    have hd : Module.finrank ℝ (Space 6) = 6 := by simp
    unfold μ
    have he : (6:ℝ) = (Module.finrank ℝ (Space 6) : ℝ) := by rw [hd];norm_num
    rw [he]
    infer_instance
  have ht : μ (A '' s) ≤ μ (R '' s) := by
    have he := MetricVolume.compare (m:=6) (g:=A) (f:=R) (s:=s) (K:=1)
      (fun x _ y _ => by simpa [dist_eq_norm,map_sub] using h (x-y))
    simpa using he
  rw [Measure.addHaar_image_continuousLinearMap μ A,
    Measure.addHaar_image_continuousLinearMap μ R] at ht
  have hm : μ s ≠ ⊤ := measure_ball_lt_top.ne
  have hp : (μ s).toReal > 0 :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:Space 6) one_pos).ne' hm
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at he
  exact le_of_mul_le_mul_right he hp

theorem det_scale {A R : Space 6 →L[ℝ] Space 6} (hk : 0 ≤ k)
    (h : ∀ v, k^2 * ‖A v‖^2 ≤ ‖R v‖^2) : k^6 * |A.det| ≤ |R.det| := by
  have hu (v : Space 6) : ‖(k • A) v‖ ≤ ‖R v‖ := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact h v
  have he := det_compare hu
  have hd : (k • A).det = k^6 * A.det := by
    change LinearMap.det (k • A.toLinearMap) = _
    rw [LinearMap.det_smul,show Module.finrank ℝ (Space 6) = 6 by simp]
  rwa [hd,abs_mul,abs_of_nonneg (pow_nonneg hk _)] at he

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Seven Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 7 → E} {N : E} {W J : Mat 6} {a k : ℝ}

def projectMap (C : Fin 7 → E) (Z : Space 6 →L[ℝ] E) : Space 6 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 6 => inner ℝ (Z v) (C i.succ))
      map_add' := by intro x y;ext i;simp [map_add,inner_add_left]
      map_smul' := by intro a x;ext i;simp [map_smul,real_inner_smul_left] }

theorem project_norm (hd : Module.finrank ℝ E = 7) (hc : Orthonormal ℝ C)
    (Z : Space 6 →L[ℝ] E) (hz : ∀ v, inner ℝ (Z v) (C 0) = 0) (v : Space 6) :
    ‖projectMap C Z v‖ ^ 2 = ‖Z v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← resolution hd hc (Z v),
    Fin.sum_univ_succ,hz,zero_mul,zero_add,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply,conj_trivial]
  rfl

theorem project_det (C : Fin 7 → E) (Z : Space 6 →L[ℝ] E) :
    (projectMap C Z).det = (columns C (Z ∘ axis)).det := by
  let e := PiLp.basisFun 2 ℝ (Fin 6)
  have he : LinearMap.toMatrix e e (projectMap C Z).toLinearMap = columns C (Z ∘ axis) := by
    ext i j
    simp [e,axis,columns,LinearMap.toMatrix_apply,projectMap]
  rw [← he,LinearMap.det_toMatrix]

end ExitProjection
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
open Intrinsic Rigidity Seven Radial Matrix MeasureTheory
open scoped NNReal ENNReal
namespace ExitProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : Fin 7 → E} {N : E} {W J : Mat 6} {a k : ℝ}

theorem slice_projection [FiniteDimensional ℝ E] {R : Space 6 →L[ℝ] Space 6}
    (hd : Module.finrank ℝ E = 7) (hb : Orthonormal ℝ B) (hn : ‖N‖ = 1)
    (Z : Space 6 →L[ℝ] E) (hz : ∀ v, inner ℝ (Z v) N = 0)
    (ha : inner ℝ (B 0) N = a) (hw : Wᵀ * W = 1) (hp : 0 < a)
    (hj : ∀ i j : Fin 6, inner ℝ (Z (axis j)) (B i.succ) = (J * W) i j)
    (hJ : 0 ≤ J.det) (hk : 0 ≤ k) (hr : ∀ v, k^2 * ‖Z v‖^2 ≤ ‖R v‖^2) :
    k^6 * (J.det/a) ≤ |R.det| := by
  obtain ⟨e,he⟩ := complete_direction hn hd
  let C : Fin 7 → E := Fin.cons N e
  have h₀ : C 0 = N := Fin.cons_zero _ _
  have he' : Orthonormal ℝ C := he
  have h₁ : ∀ v, inner ℝ (Z v) (C 0) = 0 := by rw [h₀];exact hz
  let T := assemble (Z:=Z ∘ axis) hd hb he' (show inner ℝ (B 0) (C 0) = a by rw [h₀,ha])
    (fun j => h₁ (axis j)) hw hj
  have ht := T.blocks.det hp hJ
  have hv := abs_det_gram (A:=W) (D:=1) (by simpa)
  rw [det_one,abs_one] at hv
  rw [det_mul,abs_mul,det_transpose,hv,mul_one,← project_det] at ht
  rw [← ht]
  apply det_scale hk
  intro v
  rw [project_norm hd he' Z h₁]
  exact hr v

end ExitProjection
end BoundaryArea.LC
end
end

/-! ## SliceLevels -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 构造等深截面及投影映射。由最短弦的不分叉与等深面垂足唯一性得到单射性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY1 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

def selected (K r : ℝ) := {v | v ∈ regularDirs (exitMatrix hc c) p ∧ K*r < (2*half (p,X₀ v))^2}

structure Level (K k r : ℝ) where
  B : ℝ
  δ : ℝ
  positive : 0 < r
  curvature : k ∈ Ioo (0:ℝ) 1
  profile : ∀ v ∈ regularDirs (exitMatrix hc c) p,
    Profile (depthM ∘ backChord hc c p v) (2*half (p,X₀ v)) (b₀ (p,X₀ v)) B k δ
  crossing : ∀ v ∈ selected hc c p K r, ∃ t,
    Crossing (depthM ∘ backChord hc c p v) (2*half (p,X₀ v)) (b₀ (p,X₀ v)) k δ K r t
  chart : ∀ q ∈ (I7).boundary M, ∀ y ∈ ball q δ,
    ∃ z : (I7).boundary M, ∃ b : WallTube z, ∃ A : ℝ, b.Patch A k y
  inject : ∀ y z : M, footM y ∈ (I7).boundary M → depthM y = r →
      footM y = footM z → depthM z = r → y = z

include h in
theorem regular_profile (hr : RicciSign I7 M) {B k δ : ℝ} (hB : 0 < B) (hk : 0 < k)
    (hδ : 0 < δ) (hd : ∀ {γ : ℝ → M} {L : ℝ}, 0 < L → UnitSegment γ L →
      MapsTo γ (Ioo 0 L) ((I7).interior M) → γ 0 ∈ (I7).boundary M →
      ∀ s ∈ Icc 0 L, s < δ → DepthAt (depthM ∘ γ) L B k s) :
    Profile (depthM ∘ (Γ₀)) ℓ₀ β₀ B k δ := by
  obtain ⟨hl,hb,hu,_⟩ := density_inward hc c p u h hr
  obtain ⟨hst,hv⟩ := back_start hc c p u h
  obtain ⟨hs,hi,he⟩ := back_data hc c p u h
  exact ⟨hl,hb,hu,hB,hk,hδ,hst,hv,hd hl hs hi (by rw [he];exact (X₀ u).property)⟩

theorem levels (hr : RicciSign I7 M) :
    ∃ K > 0, (∀ v ∈ regularDirs (exitMatrix hc c) p, 2*half (p,X₀ v) ≤ K*b₀ (p,X₀ v)) ∧
    ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (Level hc c p K k r) := by
  obtain ⟨B,hB,hd⟩ := depth_uniform hc
  obtain ⟨s,hs,hs'⟩ := hd (1/2) (by constructor <;> norm_num)
  obtain ⟨C,hC,hc'⟩ := length_control (show 0 < diam (univ : Set M) + 1 from
    add_pos_of_nonneg_of_pos diam_nonneg one_pos) hs hB
  have hv : ∀ v ∈ regularDirs (exitMatrix hc c) p, 2*half (p,X₀ v) ≤ C*b₀ (p,X₀ v) := by
    intro v h
    apply hc' (regular_profile hc c p v h hr hB (by norm_num) hs hs')
    rw [Shot.length_eq]
    exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K,hK⟩ := large_exists B C
  obtain ⟨η,hη,hI⟩ := collar_injective hc
  refine ⟨K,hK.1,fun v h => (hv v h).trans (mul_le_mul_of_nonneg_right hK.2.2.1
    (density_inward hc c p v h hr).2.1.le),?_⟩
  intro k hk
  obtain ⟨s',hs₁,h₁⟩ := hd k hk
  obtain ⟨A,_,w,hw,h₂⟩ := patch_radius hc hk
  let δ := min s' w
  have hδ : 0 < δ := lt_min hs₁ hw
  have hp (v) (h : v ∈ regularDirs (exitMatrix hc c) p) :=
    regular_profile hc c p v h hr hB hk.1 hδ
      (fun hl hu hi hh t ht ht' => h₁ hl hu hi hh t ht (lt_of_lt_of_le ht' (min_le_left _ _)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ^2/(2*C) by positivity))]
    with r h₃ h₄ h₅
  refine ⟨⟨B,δ,h₃,hk,hp,?_,?_,?_⟩⟩
  · intro v h
    exact (hp v h.1).crossing hC (hv v h.1) hK h₃ h₅ h.2
  · intro q hq y hy
    obtain ⟨z,b,hh⟩ := h₂ q hq
    exact ⟨z,b,A,hh y (ball_subset_ball (min_le_right _ _) hy)⟩
  · intro y z hy he₁ he he₂
    exact hI y z hy (he₁.trans_lt h₄) he (he₁.trans he₂.symm)

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY2 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I7 M]

theorem segment_prefix {η : ℝ → M} {T : ℝ} (hT : 0 < T) (hL : T < L)
    (hg : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I7).interior M))
    (he : UnitSegment η T) (h₀ : γ 0 = η 0) (h₁ : γ T = η T) :
    ∀ s ∈ Icc 0 T, γ s = η s := by
  let f := fun s => if s ≤ T then η s else γ s
  have h : T ∈ Icc 0 L := ⟨hT.le,hL.le⟩
  have h' : 0 ∈ Icc 0 L := left_mem_Icc.mpr (hT.trans hL).le
  have step (s) (hs : s ∈ Icc 0 L) (t) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      dist (f s) (f t) = |s-t| := by
    unfold f
    by_cases hu : t ≤ T
    · rw [if_pos (hst.trans hu),if_pos hu,he s ⟨hs.1,hst.trans hu⟩ t ⟨ht.1,hu⟩]
    rw [if_neg hu]
    by_cases hv : s ≤ T
    · rw [if_pos hv,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
      have hm := dist_triangle (η s) (γ T) (γ t)
      have hn := dist_triangle (γ 0) (η s) (γ t)
      rw [hg T h t ht,h₁,he s ⟨hs.1,hv⟩ _ (right_mem_Icc.mpr hT.le),
        abs_of_nonpos (sub_nonpos.mpr hv),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hu))] at hm
      rw [hg 0 h' t ht,h₀,he _ (left_mem_Icc.mpr hT.le) s ⟨hs.1,hv⟩,
        abs_of_nonpos (sub_nonpos.mpr hs.1),abs_of_nonpos (sub_nonpos.mpr ht.1)] at hn
      linarith
    rw [if_neg hv,hg s hs t ht]
  have hf : UnitSegment f L := by
    intro s hs t ht
    rcases le_total s t with hst|hst
    · exact step s hs t ht hst
    rw [dist_comm,abs_sub_comm]
    exact step t ht s hs hst
  have hback : MapsTo (fun s => γ (L-s)) (Ioo 0 L) ((I7).interior M) :=
    fun _ hs => hi ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  have ha : (fun s => γ (L-s)) =ᶠ[𝓝[≥] (0:ℝ)] (fun s => f (L-s)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hL))] with s hs
    change s < L-T at hs
    exact (if_neg (show ¬ L-s ≤ T by linarith)).symm
  have hx := segment_unique (hg.backwards le_rfl le_rfl) (hf.backwards le_rfl le_rfl) hback ha
  intro s hs
  have hy := hx (show L-s ∈ Icc 0 L from
    ⟨sub_nonneg.mpr (hs.2.trans hL.le),sub_le_self _ hs.1⟩)
  simpa [f,hs.2] using hy

end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY3 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

include h in
theorem interior_direction {v : Dir} (hv : v ∈ regularDirs (exitMatrix hc c) p)
    {s t : ℝ} (hs : s ∈ Ioo 0 ℓ₀) (ht : t ∈ Ioo 0 (2*half (p,X₀ v)))
    (he : (A₀).F (s • (u:Space 7)) = (A₀).F (t • (v:Space 7))) : u = v := by
  let d := radialSolution hc c p v hv
  have e : s = t := by
    have ha := (J₀).unit _ (left_mem_Icc.mpr (J₀).length.le) s (Ioo_subset_Icc_self hs)
    have hb := d.unit _ (left_mem_Icc.mpr d.length.le) t (Ioo_subset_Icc_self ht)
    dsimp only at ha hb
    rw [zero_smul,he,zero_sub,abs_neg,abs_of_pos hs.1] at ha
    rw [zero_smul,zero_sub,abs_neg,abs_of_pos ht.1] at hb
    exact ha.symm.trans hb
  subst t
  apply (polarAt_full hc c p).initial_inj hs.1
    (mem_of_mem_nhds (domain_open hc c p u h hs))
    (mem_of_mem_nhds (domain_open hc c p v hv ht))
  exact segment_prefix hs.1 hs.2 (J₀).unit (J₀).inside
    (fun x hx y hy => d.unit x (Icc_subset_Icc_right ht.2.le hx) y
      (Icc_subset_Icc_right ht.2.le hy)) (by simp) he

theorem length_cont (hu : u ∈ regularDirs (exitMatrix hc c) p) :
    ContinuousAt (fun v => 2 * half (p,X₀ v)) u := by
  have ho : IsOpen (regularDirs (exitMatrix hc c) p) := by
    change IsOpen (regularDirs ((E₀).matrixAt hc c) p)
    rw [(E₀).directions hc c p];exact isOpen_interior
  have hh : ContinuousAt X₀ u := ((polarAt_full hc c p).hit_continuous hc
    (fun v hv => (E₀).actual_hit hc c p hv)).continuousAt (ho.mem_nhds hu)
  have he : (fun v => 2 * half (p,X₀ v)) = (fun v => dist (p:M) (X₀ v:M)) :=
    funext fun _ => Shot.length_eq _ _
  rw [he]
  exact continuousAt_const.dist (continuous_subtype_val.continuousAt.comp hh)

theorem selected_open (K r : ℝ) : IsOpen (selected hc c p K r) := by
  have ho : IsOpen (regularDirs (exitMatrix hc c) p) := by
    change IsOpen (regularDirs ((E₀).matrixAt hc c) p)
    rw [(E₀).directions hc c p];exact isOpen_interior
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  filter_upwards [ho.mem_nhds hv.1,
    ((length_cont hc c p v hv.1).pow 2).eventually (eventually_gt_nhds hv.2)] with w hw h'
  exact ⟨hw,h'⟩

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY4 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

open Classical in
def step (v : Dir) := if h : v ∈ R₀ then (d.crossing v h).choose else 0

def radius (v : Dir) := 2*half (p,X₀ v) - d.step v
def point (v : Dir) := (A₀).F (d.radius v • (v:Space 7))
def rate (v : Dir) := depthRate (backChord hc c p v) (2*half (p,X₀ v)) (d.step v)

theorem step_spec (hu : u ∈ R₀) :
    Crossing (depthM ∘ (Γ₀)) ℓ₀ β₀ k d.δ K r (d.step u) := by
  rw [step,dif_pos hu]
  exact (d.crossing u hu).choose_spec

theorem radius_mem (hu : u ∈ R₀) : d.radius u ∈ Ioo 0 ℓ₀ :=
  ⟨sub_pos.mpr (d.step_spec u hu).step.2,sub_lt_self _ (d.step_spec u hu).step.1⟩

theorem local_patch (hu : u ∈ R₀) :
    ∃ z : (I7).boundary M, ∃ b : WallTube z, ∃ A : ℝ, b.Patch A k (d.point u) := by
  obtain ⟨hs,_,hw⟩ := back_data hc c p u hu.1
  have ht := d.step_spec u hu
  apply d.chart (X₀ u) (X₀ u).property
  have he := hs _ (Ioo_subset_Icc_self ht.step) _ (left_mem_Icc.mpr (d.profile u hu.1).length.le)
  rw [hw,sub_zero,abs_of_pos ht.step.1] at he
  exact mem_ball.mpr (he.trans_lt ht.small)

theorem wall (hu : u ∈ R₀) : footM (d.point u) ∈ (I7).boundary M := by
  obtain ⟨_,_,_,hp⟩ := d.local_patch u hu
  exact hp.foot_wall

open Classical in
def project (v : Dir) : (I7).boundary M := if h : v ∈ R₀ then ⟨_,d.wall v h⟩ else p

theorem project_eq (hu : u ∈ R₀) : (d.project u : M) = footM (d.point u) := by
  rw [project,dif_pos hu]

theorem project_inj : InjOn d.project R₀ := by
  intro v hv w hw he
  have hf := congrArg Subtype.val he
  rw [d.project_eq v hv,d.project_eq w hw] at hf
  have h₁ : depthM (d.point v) = r := (d.step_spec v hv).target
  have h₂ : depthM (d.point w) = r := (d.step_spec w hw).target
  exact interior_direction hc c p v hv.1 hw.1 (d.radius_mem v hv) (d.radius_mem w hw)
    (d.inject _ _ (d.wall v hv) h₁ hf h₂)

end Level

end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## SliceImplicit -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 由正横截角构造局部光滑半径，并验证在浅层上的最近点连续性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY5 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

include h in
theorem interior_germ {s : ℝ} (hs : s ∈ Ioo 0 ℓ₀) {x : M}
    (hx : (A₀).F (s • (u:Space 7)) ∈ (extChartAt I7 x).source) :
    ContinuousAt (A₀).F (s • (u:Space 7)) ∧
    ContDiffAt ℝ 1 (extChartAt I7 x ∘ (A₀).F) (s • (u:Space 7)) := by
  let z := s • (u:Space 7)
  have ho : (A₀).toFlow.D ∈ 𝓝 z := domain_open hc c p u h hs
  have hz := mem_of_mem_nhds ho
  have ha : ContinuousAt (A₀).F z :=
    ((A₀).cont z hz.1).continuousAt (mem_of_superset ho inter_subset_left)
  refine ⟨ha,?_⟩
  obtain ⟨q,_,B,_,_,hd,hh⟩ := (polarAt_full hc c p).metric z hz
  rw [nhdsWithin_eq_nhds.mpr ho] at hh
  have hq := hh.self_of_nhds.1.1
  have hb := hh.self_of_nhds.1.2.1
  have hi : (A₀).F z ∈ (I7).interior M := (J₀).inside hs
  have hn := mem_interior_iff_mem_nhds.mp (interior_chart hq hi)
  let T := extChartAt I7 x ∘ (extChartAt I7 q).symm
  have ht : ContDiffAt ℝ 1 T (B z) := by
    rw [← hb]
    exact ((change_smooth hq hx).contDiffAt hn).of_le (by norm_num)
  apply (ht.comp z hd).congr_of_eventuallyEq
  filter_upwards [hh] with y hy
  simp only [T,Function.comp_apply,← hy.1.2.1,(extChartAt I7 q).left_inv hy.1.1]

theorem derivative_back {s : ℝ} (hs : s ∈ Ioo 0 ℓ₀)
    (hd : DifferentiableAt ℝ (depthM ∘ (A₀).F) (s • (u:Space 7))) :
    depthRate (Γ₀) ℓ₀ (ℓ₀-s) = -fderiv ℝ (depthM ∘ (A₀).F) (s • (u:Space 7)) (u:Space 7) := by
  have he : HasDerivAt (fun t : ℝ => (ℓ₀-t) • (u:Space 7)) (-(u:Space 7)) (ℓ₀-s) := by
    simpa using (((hasDerivAt_id' (ℓ₀-s)).const_sub ℓ₀).smul_const (u:Space 7))
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ he
    (by simp : s • (u:Space 7) = (ℓ₀-(ℓ₀-s)) • (u:Space 7))
  rw [map_neg] at hh
  exact hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hs.1.trans hs.2) _
    ⟨(sub_pos.mpr hs.2).le,sub_le_self _ hs.1.le⟩)

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY6 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

theorem smooth_depth (hu : u ∈ R₀) :
    ContDiffAt ℝ 1 (depthM ∘ (A₀).F) (d.radius u • (u:Space 7)) := by
  obtain ⟨z,b,_,hp⟩ := d.local_patch u hu
  obtain ⟨ht,hg⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  have hd := hp.smooth.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have he : depthM ∘ (A₀).F =ᶠ[𝓝 (d.radius u • (u:Space 7))]
      b.d.depth ∘ (extChartAt I7 (z:M) ∘ (A₀).F) := ht.eventually hp.depth
  exact (hd.comp _ (f:=extChartAt I7 (z:M) ∘ (A₀).F) hg).congr_of_eventuallyEq he

theorem slope_at (hu : u ∈ R₀) :
    fderiv ℝ (depthM ∘ (A₀).F) (d.radius u • (u:Space 7)) (u:Space 7) = -d.rate u := by
  have hh := derivative_back hc c p u (d.radius_mem u hu) ((d.smooth_depth u hu).differentiableAt le_rfl)
  have he : ℓ₀ - d.radius u = d.step u := sub_sub_cancel _ _
  rw [he] at hh
  unfold rate
  rw [hh,neg_neg]

theorem radial_implicit (hu : u ∈ R₀) :
    ∃ τ : Space 7 → ℝ, ContDiffAt ℝ 1 τ (u:Space 7) ∧ τ u = d.radius u ∧
      ∀ᶠ v : Dir in 𝓝 u, τ v = d.radius v := by
  let H := depthM ∘ (A₀).F
  let z := d.radius u • (u:Space 7)
  have hd : ContDiffAt ℝ 1 H z := d.smooth_depth u hu
  have he : H z = r := (d.step_spec u hu).target
  have ha : 0 < d.rate u := (d.step_spec u hu).pos
  have hh : fderiv ℝ H z (u:Space 7) < 0 := (d.slope_at u hu).trans_lt (neg_neg_of_pos ha)
  have hn : fderiv ℝ (fun y => H y - r) z (u:Space 7) ≠ 0 := by
    rw [((hd.differentiableAt le_rfl).hasFDerivAt.sub_const r).fderiv]
    exact hh.ne
  obtain ⟨τ,hτ,h₁,h₂,_⟩ := solve_last (l:=d.radius u) (u:=(u:Space 7))
    (hd.sub contDiffAt_const) (sub_eq_zero.mpr he) hn
  refine ⟨τ,hτ,h₁,?_⟩
  have hv : ContinuousAt (fun v : Dir => τ v) u :=
    hτ.continuousAt.comp continuous_subtype_val.continuousAt
  have hl := length_cont hc c p u hu.1
  have hw : ContinuousAt (fun v : Dir => τ v • (v:Space 7)) u :=
    hv.smul continuous_subtype_val.continuousAt
  have ht : Tendsto (fun v : Dir => τ v • (v:Space 7)) (𝓝 u) (𝓝 z) := by
    simpa only [h₁,z] using hw.tendsto
  have h₃ : ContinuousAt (fun v : Dir => fderiv ℝ H (τ v • (v:Space 7)) (v:Space 7)) u := by
    have ht' : ContinuousAt (fun v : Dir => fderiv ℝ H (τ v • (v:Space 7))) u := by
      have hj := (hd.fderiv_right (m:=0) (by norm_num)).continuousAt.tendsto.comp ht
      unfold ContinuousAt
      dsimp only
      rw [h₁]
      exact hj
    exact ht'.clm_apply continuous_subtype_val.continuousAt
  have hp : 0 < τ u := h₁.symm ▸ (d.radius_mem u hu).1
  have hq : τ u < ℓ₀ := h₁.symm ▸ (d.radius_mem u hu).2
  have hd' : ℓ₀ - τ u < d.δ := by rw [h₁,radius,sub_sub_cancel];exact (d.step_spec u hu).small
  have hg : fderiv ℝ H (τ u • (u:Space 7)) (u:Space 7) < 0 := by rw [h₁];exact hh
  filter_upwards [(selected_open hc c p K r).mem_nhds hu,hv.eventually (eventually_gt_nhds hp),
    (hl.sub hv).eventually (eventually_gt_nhds (sub_pos.mpr hq)),
    (hl.sub hv).eventually (eventually_lt_nhds hd'),h₃.eventually (eventually_lt_nhds hg),
    ht.eventually (hd.eventually (by simp)),continuous_subtype_val.continuousAt.eventually h₂]
    with v h hpos hlt hδ hs hdiff heq
  let L := 2*half (p,X₀ v)
  have hmem : τ v ∈ Ioo 0 L := ⟨hpos,sub_pos.mp hlt⟩
  have hV := derivative_back hc c p v hmem (hdiff.differentiableAt le_rfl)
  have hV' : 0 < depthRate (backChord hc c p v) L (L-τ v) := hV.symm ▸ neg_pos.mpr hs
  have hx : (depthM ∘ backChord hc c p v) (L-τ v) = r := by
    change H ((L-(L-τ v)) • (v:Space 7)) = r
    rw [sub_sub_cancel]
    exact sub_eq_zero.mp heq
  have hy := d.step_spec v h
  have hz := (d.profile v h.1).single (s:=L-τ v) ⟨hlt,sub_lt_self _ hpos⟩ hy.step hδ hy.small
    hV' hy.pos (hx.trans hy.target.symm)
  change τ v = L - d.step v
  rw [← hz,sub_sub_cancel]

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY7 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi


variable [IsRiemannianManifold I7 M] [CompactSpace M]

theorem foot_continuous (hc : (height7.boundaryForm M).lower 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y := by
  have h (p : (I7).boundary M) : ∀ᶠ y in 𝓝 (p:M), ContinuousAt footM y := by
    obtain ⟨b⟩ := wall_tube hc p
    obtain ⟨B,_,hb⟩ := b.patches hc (k:=1/2) (by constructor <;> norm_num)
    let φ := extChartAt I7 (p:M)
    filter_upwards [hb,eventually_eventually_nhds.mpr (b.identify hc),
      eventually_eventually_nhds.mpr hb] with y hy he hs
    have ht : ContinuousAt b.z y :=
      hy.smoothFoot.continuousAt.tendsto.comp (continuousAt_extChartAt' hy.src).tendsto
    have hm : ∀ᶠ q in 𝓝 y, b.z q ∈ φ.target := by
      filter_upwards [he,hs] with q hq hp
      rw [← hq.2.2.1]
      exact φ.map_source hp.foot_src
    have hf : ContinuousWithinAt φ.symm φ.target (b.z y) :=
      continuousOn_extChartAt_symm (p:M) (b.z y) hm.self_of_nhds
    have hu : Tendsto b.z (𝓝 y) (𝓝[φ.target] b.z y) := tendsto_nhdsWithin_iff.mpr ⟨ht.tendsto,hm⟩
    have ht' : ContinuousAt b.base y := hf.tendsto.comp hu
    exact ht'.congr_of_eventuallyEq (he.mono fun _ h' => h'.1)
  obtain ⟨δ,hδ,hw⟩ := uniform_collar (P:=fun (_ : Unit) y => ContinuousAt footM y)
    (fun q : (I7).boundary M => ⟨(),h q⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  intro y hy he
  obtain ⟨_,hu⟩ := hw _ hy
  exact hu y (by rw [mem_ball,dist_comm];exact he.trans_lt hr)

end BoundaryArea.Seven
end
end

/-! ## SliceDifferential -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 截面上的真实位置微分，垂足图的度量公式，以及切向恒等式。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY8 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

include hc c in
theorem chart_on_patch {f : Space 6 → (I7).boundary M} {a : Space 6} {q : M}
    (hp : (f a:M) ∈ (extChartAt I7 q).source)
    (hf : ContinuousAt f a)
    (hs : ContDiffAt ℝ 1 (fun y => extChartAt I7 q (f y:M)) a) :
    let X := (E₀).dst (f a) ∘ f
    let Y := fun y => extChartAt I7 q (f y:M)
    ContDiffAt ℝ 1 X a ∧ ∀ v : Space 6, ‖fderiv ℝ X a v‖^2 =
      metricIn I7 q (Y a) (fderiv ℝ Y a v) (fderiv ℝ Y a v) := by
  intro X Y
  let x := f a
  let U := extChartAt I7 q
  let V := extChartAt I7 (x:M)
  let A := tangentCoordChange I7 q (x:M) (x:M)
  let G := V ∘ U.symm
  have hx : (x:M) ∈ V.source := mem_extChartAt_source _
  have h₀ : ContinuousAt (fun y => (f y:M)) a := continuous_subtype_val.continuousAt.comp hf
  have he : rawChart x ∘ f =ᶠ[𝓝 a] G ∘ Y := by
    filter_upwards [h₀.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with y hy
    simp only [rawChart,G,Y,V,U,Function.comp_apply,(extChartAt I7 q).left_inv hy]
  have hd : HasFDerivAt (rawChart x ∘ f) (A.comp (fderiv ℝ Y a)) a := by
    have h := hasFDerivWithinAt_tangentCoordChange ⟨hp,hx⟩
    exact (h.comp_hasFDerivAt (t:=range I7) a (hs.differentiableAt le_rfl).hasFDerivAt
      (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq he
  have hr : ContDiffAt ℝ 1 (rawChart x ∘ f) a := by
    have ht : ContDiffWithinAt ℝ 1 G (range I7) (Y a) := (change_smooth hp hx).of_le (by norm_num)
    have hh : ContDiffWithinAt ℝ 1 (G ∘ Y) univ a :=
      ht.comp a hs.contDiffWithinAt (fun y _ => mem_range_self _)
    exact (contDiffWithinAt_univ.mp hh).congr_of_eventuallyEq he
  have hw : ContDiffAt ℝ 1 X a := by
    obtain ⟨T,hT⟩ := (E₀).project x
    exact (T.contDiff.comp_contDiffAt a hr).congr_of_eventuallyEq (hf.eventually hT)
  refine ⟨hw,?_⟩
  intro v
  obtain ⟨L,hL,hl⟩ := model_orth hc c x
  have hg := chart_inner hL ((E₀).target_orth x) (a:=f) (z:=a) rfl hf
    (L.hasFDerivAt.comp _ hd) (hw.differentiableAt le_rfl).hasFDerivAt v v
  have hm := metric_center I7 (x:M) ((coframe I7 (x:M)).symm (A (fderiv ℝ Y a v)))
    ((coframe I7 (x:M)).symm (A (fderiv ℝ Y a v)))
  rw [ContinuousLinearEquiv.apply_symm_apply,hl] at hm
  rw [← real_inner_self_eq_norm_sq]
  exact hg.symm.trans (hm.symm.trans (metric_change hp hx _ _).symm)

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY9 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

def location (v : Dir) := d.radius v • (v:Space 7)

theorem location_diff (hu : u ∈ R₀) :
    let X := d.location ∘ (P₀).symm
    ContDiffAt ℝ 1 X a₀ ∧ X a₀ = z₀ ∧ ∀ v : Space 6, ∃ a : ℝ,
      fderiv ℝ X a₀ v = s₀ • ((E₀).S u v) + a • (u:Space 7) := by
  intro X
  let P := P₀
  let W := fun a => (P.symm a : Space 7)
  have hl : P.symm (P u) = u := P.left_inv ((E₀).src_mem u)
  have hw : W a₀ = (u:Space 7) := congrArg Subtype.val hl
  obtain ⟨τ,hτ,h₁,h₂⟩ := d.radial_implicit u hu
  have hp : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht := (P.continuousAt_symm (P.map_source ((E₀).src_mem u))).tendsto
    rwa [hl] at ht
  have hs : ContDiffAt ℝ 1 W a₀ := (E₀).smooth u
  have hh : ContDiffAt ℝ 1 τ (W a₀) := hw.symm ▸ hτ
  have ht := hh.comp a₀ hs
  have he : X =ᶠ[𝓝 a₀] (fun a => τ (W a) • W a) := by
    filter_upwards [hp.eventually h₂] with a ha
    exact congrArg (fun s => s • W a) ha.symm
  have ha : τ (W a₀) = s₀ := by rw [hw,h₁]
  refine ⟨(ht.smul hs).congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.eq_of_nhds,ha,hw]
  · intro v
    let L := fderiv ℝ (τ ∘ W) a₀
    have hv := ((ht.differentiableAt le_rfl).hasFDerivAt.smul ((E₀).S_deriv u)).congr_of_eventuallyEq he
    refine ⟨L v,?_⟩
    rw [hv.fderiv]
    change τ (W a₀) • (E₀).S u v + L v • W a₀ = _
    rw [ha,hw]

theorem point_cont (hu : u ∈ R₀) : ContinuousAt d.point u := by
  obtain ⟨z,b,_,hp⟩ := d.local_patch u hu
  obtain ⟨hf,_⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  obtain ⟨τ,hτ,h₁,h₂⟩ := d.radial_implicit u hu
  have hs : ContinuousAt (fun v : Dir => τ v) u :=
    hτ.continuousAt.comp continuous_subtype_val.continuousAt
  have hd : ContinuousAt d.radius u := hs.congr_of_eventuallyEq (h₂.mono fun _ h => h.symm)
  exact hf.tendsto.comp (hd.smul continuous_subtype_val.continuousAt).tendsto

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY10 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

def surfaceMap (u : Dir) (q : M) :=
  extChartAt I7 q ∘ d.point ∘ ((E₀).src u).symm
def surfaceDiff (u : Dir) (q : M) := fderiv ℝ (d.surfaceMap u q) ((E₀).src u u)
def onWall (u : Dir) := d.project ∘ ((E₀).src u).symm
def coordinateMap (u : Dir) := (E₀).dst (d.project u) ∘ d.onWall u
def wallDiff (u : Dir) := fderiv ℝ (d.coordinateMap u) ((E₀).src u u)

theorem surface_diff (hu : u ∈ R₀) {q : M} (hp : y₀ ∈ (extChartAt I7 q).source) :
    ContDiffAt ℝ 1 (d.surfaceMap u q) a₀ ∧ d.surfaceMap u q a₀ = extChartAt I7 q y₀ ∧
    ∀ v : Space 6, ∃ a : ℝ, d.surfaceDiff u q v =
      fderiv ℝ (extChartAt I7 q ∘ (A₀).F) z₀ (s₀ • ((E₀).S u v) + a • (u:Space 7)) := by
  let X := d.location ∘ (P₀).symm
  let G := extChartAt I7 q ∘ (A₀).F
  obtain ⟨hs,he,hz⟩ := d.location_diff u hu
  have hd : ContDiffAt ℝ 1 G z₀ := (interior_germ hc c p u hu.1 (d.radius_mem u hu) hp).2
  have hg : ContDiffAt ℝ 1 G (X a₀) := by rw [show X a₀ = z₀ from he];exact hd
  refine ⟨hg.comp _ hs,congrArg G he,?_⟩
  intro v
  obtain ⟨a,ha⟩ := hz v
  refine ⟨a,?_⟩
  change fderiv ℝ (G ∘ X) a₀ v = _
  rw [((hg.differentiableAt le_rfl).hasFDerivAt.comp a₀
    (hs.differentiableAt le_rfl).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,show X a₀ = z₀ from he,ha]

variable (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)
include hcont in
theorem project_cont (hu : u ∈ R₀) : ContinuousAt d.project u := by
  have hp := hcont _ (d.wall u hu) (d.step_spec u hu).target
  have hd : ContinuousAt (fun v => (d.project v : M)) u :=
    (hp.comp (d.point_cont u hu)).congr_of_eventuallyEq
      (by filter_upwards [(selected_open hc c p K r).mem_nhds hu] with v hv
          exact d.project_eq v hv)
  unfold ContinuousAt
  conv => rhs;rw [nhds_subtype_eq_comap]
  rw [tendsto_comap_iff]
  exact hd.tendsto

theorem param_limit : Tendsto (P₀).symm (𝓝 a₀) (𝓝 u) := by
  have hh := ((P₀).continuousAt_symm ((P₀).map_source ((E₀).src_mem u))).tendsto
  rwa [(P₀).left_inv ((E₀).src_mem u)] at hh

theorem point_limit (hu : u ∈ R₀) : Tendsto (d.point ∘ (P₀).symm) (𝓝 a₀) (𝓝 y₀) :=
  (d.point_cont u hu).tendsto.comp (param_limit (hc:=hc) (c:=c) u)

theorem horizontal (hu : u ∈ R₀) {q : (I7).boundary M} {b : WallTube q} {A : ℝ}
    (hp : b.Patch A k y₀) (v : Space 6) :
    fderiv ℝ b.d.depth (extChartAt I7 (q:M) y₀) (d.surfaceDiff u q v) = 0 := by
  obtain ⟨hs,he,_⟩ := d.surface_diff u hu hp.src
  have hd : DifferentiableAt ℝ b.d.depth (d.surfaceMap u q a₀) := by
    rw [he];exact hp.smooth.differentiableAt (by norm_num)
  have hg : b.d.depth ∘ d.surfaceMap u q =ᶠ[𝓝 a₀] (fun _ => r) := by
    filter_upwards [(d.point_limit u hu).eventually hp.depth,
      (param_limit (hc:=hc) (c:=c) u).eventually ((selected_open hc c p K r).eventually_mem hu)] with x hx hh
    exact hx.symm.trans (d.step_spec _ hh).target
  have hi := (hd.hasFDerivAt.comp a₀ (hs.differentiableAt le_rfl).hasFDerivAt).congr_of_eventuallyEq hg.symm
  rw [he] at hi
  exact DFunLike.congr_fun (hi.unique (hasFDerivAt_const r a₀)) v

end Level

end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## SliceFrame -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在真实切空间内核对垂足的微分、深度导数与单位切向量。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY13 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)
variable (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)

include hcont in
theorem projection_diff (hu : u ∈ R₀) {q : (I7).boundary M} {b : WallTube q} {A : ℝ}
    (hp : b.Patch A k y₀) :
    ContDiffAt ℝ 1 (d.coordinateMap u) a₀ ∧
    ∀ v : Space 6, (1+k*r)^2 * b.g (extChartAt I7 (q:M) y₀)
        (d.surfaceDiff u q v) (d.surfaceDiff u q v) ≤ ‖d.wallDiff u v‖^2 := by
  let f := d.onWall u
  let Y := fun y => extChartAt I7 (q:M) (f y:M)
  have he : f a₀ = d.project u := congrArg d.project ((P₀).left_inv ((E₀).src_mem u))
  have ht : (f a₀ : M) = footM y₀ := (congrArg Subtype.val he).trans (d.project_eq u hu)
  have hf : ContinuousAt f a₀ := by
    unfold ContinuousAt
    rw [he]
    exact (d.project_cont u hcont hu).tendsto.comp (param_limit (hc:=hc) (c:=c) u)
  have hsrc : (f a₀ : M) ∈ (extChartAt I7 (q:M)).source := ht.symm ▸ hp.foot_src
  obtain ⟨hs,hy,_⟩ := d.surface_diff u hu hp.src
  have hd : ContDiffAt ℝ 1 b.d.foot (d.surfaceMap u q a₀) := by
    rw [hy];exact hp.smoothFoot.of_le (by norm_num)
  have eg : Y =ᶠ[𝓝 a₀] b.d.foot ∘ d.surfaceMap u q := by
    filter_upwards [(d.point_limit u hu).eventually hp.foot,
      (param_limit (hc:=hc) (c:=c) u).eventually ((selected_open hc c p K r).eventually_mem hu)]
        with x hx hh
    exact (congrArg (extChartAt I7 (q:M)) (d.project_eq _ hh)).trans hx
  have hY : ContDiffAt ℝ 1 Y a₀ := (hd.comp a₀ hs).congr_of_eventuallyEq eg
  obtain ⟨hc',hn⟩ := chart_on_patch hc c (f:=f) hsrc hf hY
  rw [he] at hc' hn
  refine ⟨hc',?_⟩
  intro v
  have hV := hn v
  have H : fderiv ℝ Y a₀ =
      (fderiv ℝ b.d.foot (extChartAt I7 (q:M) y₀)).comp (d.surfaceDiff u q) := by
    rw [eg.fderiv_eq,((hd.differentiableAt le_rfl).hasFDerivAt.comp a₀
      (hs.differentiableAt le_rfl).hasFDerivAt).fderiv,hy];rfl
  have he' : ‖d.wallDiff u v‖^2 = metricIn I7 (q:M) (Y a₀) (fderiv ℝ Y a₀ v) (fderiv ℝ Y a₀ v) := hV
  have h₀ : depthM y₀ = r := (d.step_spec u hu).target
  have hZ := hp.expand _ (d.horizontal u hu hp v)
  rw [h₀,b.ext (show extChartAt I7 (q:M) (footM y₀) ∈ range I7 from mem_range_self _)] at hZ
  rw [he',H,show Y a₀ = extChartAt I7 (q:M) (footM y₀) from congrArg (extChartAt I7 (q:M)) ht]
  exact hZ

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY14 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

variable {q : (I7).boundary M} {b : WallTube q} {A : ℝ}

local notation "φ₀" => extChartAt I7 (q:M)
local notation "L₀" => liftAt I7 (q:M) (d.point u)
local notation "D₁" => d.surfaceDiff u (q:M)
local notation "v₀" => b.d.normalField (extChartAt I7 (q:M) (d.point u))

theorem lift_pair (hp : b.Patch A k y₀) (v w : Space 7) :
    inner ℝ (L₀ v) (L₀ w) = b.g (φ₀ y₀) v w := by
  rw [b.ext (show φ₀ y₀ ∈ range I7 from mem_range_self _),metricIn,
    (φ₀).left_inv hp.src,metricAtPoint_apply]
  
theorem rate_rule (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    fderiv ℝ b.d.depth (φ₀ y₀)
      (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 7)) = -d.rate u := by
  obtain ⟨ht,hg⟩ := interior_germ hc c p u hu.1 (d.radius_mem u hu) hp.src
  have he : depthM ∘ (A₀).F =ᶠ[𝓝 z₀] b.d.depth ∘ (φ₀ ∘ (A₀).F) := ht.eventually hp.depth
  have hh : DifferentiableAt ℝ b.d.depth ((φ₀ ∘ (A₀).F) z₀) := hp.smooth.differentiableAt (by norm_num)
  have hf := d.slope_at u hu
  rw [he.fderiv_eq,(hh.hasFDerivAt.comp z₀ (hg.differentiableAt le_rfl).hasFDerivAt).fderiv] at hf
  exact hf


theorem tangent_lift (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    L₀ (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 7)) =
      (radialSolution hc c p u hu.1).vec 0 s₀ := by
  let j := radialSolution hc c p u hu.1
  have hs := d.radius_mem u hu
  have ht := Ioo_subset_Icc_self hs
  have hd := interior_germ hc c p u hu.1 hs hp.src
  have hv : HasDerivAt (fun t : ℝ => t • (u:Space 7)) (u:Space 7) s₀ := by
    simpa only [one_smul] using (hasDerivAt_id' s₀).smul_const (u:Space 7)
  have he : HasDerivAt (φ₀ ∘ (fun s : ℝ => (A₀).F (s • (u:Space 7))))
      (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 7)) s₀ :=
    (hd.2.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s₀ hv
  have h₀ := uniqueDiffOn_Icc j.length s₀ ht
  have hm := (segment_model hc j.length j.unit j.inside ht).derivative ht
  have hx : (fun s : ℝ => (A₀).F (s • (u:Space 7))) s₀ ∈ (φ₀).source := hp.src
  have ht' : alongChart I7 (fun s : ℝ => (A₀).F (s • (u:Space 7))) (q:M) (j.vec 0) s₀ =
      fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 7) := by
    rw [← he.hasDerivWithinAt.derivWithin h₀,← velocity_components hx (j.unit.cont _ ht) h₀ hm]
    unfold alongChart
    rw [j.tangent]
    rfl
  rw [← ht']
  exact (trivAt I7 (q:M)).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hx) _

end Level

end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## SliceColumns -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 截面投影的 Jacobi 分量与夹角公式，内移前后的径向密度比较。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY16 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

variable {q : (I7).boundary M} {b : WallTube q} {A : ℝ}

local notation "φ₀" => extChartAt I7 (q:M)
local notation "L₀" => liftAt I7 (q:M) (d.point u)
local notation "D₁" => d.surfaceDiff u (q:M)
local notation "v₀" => b.d.normalField (extChartAt I7 (q:M) (d.point u))

theorem component (hu : u ∈ R₀) (hp : b.Patch A k y₀)
    {U : Space 7 → Space 7} {L : Space 7 ≃L[ℝ] Space 7}
    (hs : Seed I7 (A₀).toFlow U) (hd : HasFDerivAt U (L : Space 7 →L[ℝ] Space 7) 0)
    (hi : ∀ a b, metricIn I7 (p:M) (extChartAt I7 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (i j : Fin 6) :
    let e := radialSolution hc c p u hu.1
    inner ℝ (L₀ (D₁ (axis j))) (e.vec i.succ s₀) =
      (e.v.J s₀ * rotation hc c p u hu.1 L) i j := by
  intro e
  let v := (E₀).S u (axis j)
  let Z := initialCoord hc c p u hu.1 L v
  have ht := d.radius_mem u hu
  have ht' := Ioo_subset_Icc_self ht
  have h₁ := (genuine_beam hc c p u hu.1) U L hs hd hi s₀ ht (q:M) hp.src v
  have h₂ : inner ℝ v (u:Space 7) = 0 := (E₀).S_normal u _
  rw [expected,h₂,mul_zero,zero_smul,zero_add] at h₁
  obtain ⟨a,ha⟩ := (d.surface_diff u hu hp.src).2.2 (axis j)
  let T := fderiv ℝ (φ₀ ∘ (A₀).F) z₀
  have hw : L₀ (T (s₀ • v)) = e.field Z s₀ := by
    rw [show T (s₀ • v) = _ from h₁]
    exact (trivAt I7 (q:M)).symmL_continuousLinearMapAt (R:=ℝ) (in_triv hp.src) _
  have h₃ : L₀ (T (u:Space 7)) = e.vec 0 s₀ := d.tangent_lift u hu hp
  have h₄ : D₁ (axis j) = T (s₀ • v + a • (u:Space 7)) := ha
  rw [h₄,map_add T,map_smul T a,map_add L₀,map_smul L₀,hw,h₃,
    inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp (e.ortho _ ht'),
    if_neg (Fin.succ_ne_zero i).symm,mul_zero,add_zero]
  exact e.coord ht' (e.v.J s₀ *ᵥ Z) i

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY17 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

variable {q : (I7).boundary M} {b : WallTube q} {A : ℝ}

local notation "φ₀" => extChartAt I7 (q:M)
local notation "L₀" => liftAt I7 (q:M) (d.point u)
local notation "D₁" => d.surfaceDiff u (q:M)
local notation "v₀" => b.d.normalField (extChartAt I7 (q:M) (d.point u))

theorem angle_projection (hu : u ∈ R₀) (hp : b.Patch A k y₀) :
    let e := radialSolution hc c p u hu.1
    let N := -L₀ v₀
    ‖N‖ = 1 ∧ inner ℝ (e.vec 0 s₀) N = d.rate u ∧
      ∀ v : Space 6, inner ℝ (L₀ (D₁ v)) N = 0 := by
  intro e N
  have hpair (v : Space 7) : inner ℝ (L₀ v) N = -fderiv ℝ b.d.depth (φ₀ y₀) v := by
    unfold N
    rw [inner_neg_right,real_inner_comm,d.lift_pair u hp,hp.grad]
  refine ⟨?_,?_,?_⟩
  · have he : inner ℝ N N = 1 := by
      unfold N
      rw [inner_neg_left,inner_neg_right,neg_neg,d.lift_pair u hp,hp.unit]
    rw [real_inner_self_eq_norm_sq] at he
    exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg N])
  · have ht : L₀ (fderiv ℝ (φ₀ ∘ (A₀).F) z₀ (u:Space 7)) = e.vec 0 s₀ :=
      d.tangent_lift u hu hp
    rw [← ht,hpair,d.rate_rule u hu hp,neg_neg]
  · intro v
    rw [hpair,d.horizontal u hu hp,neg_zero]

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY18 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

theorem density (hr : RicciSign I7 M) (hu : u ∈ R₀) :
    let e := radialSolution hc c p u hu.1
    0 < (e.v.J s₀).det ∧
    |(D₀ p u).det| * (1-d.step u/ℓ₀)^6 * (β₀/d.rate u) * (1+k*r)^6 ≤
      (1+k*r)^6 * ((e.v.J s₀).det/d.rate u) := by
  intro e
  obtain ⟨hl,hb,_,_,hd⟩ := density_inward hc c p u hu.1 hr
  have hs := d.radius_mem u hu
  have ha : 0 < d.rate u := (d.step_spec u hu).pos
  have hn : 0 < |(D₀ p u).det| := abs_pos.mpr hu.1
  have hh := hd _ hs
  have hk := d.curvature.1
  have hv := d.positive
  refine ⟨lt_of_lt_of_le (mul_pos (pow_pos (div_pos hs.1 hl) 6) (mul_pos hn hb)) hh,?_⟩
  have he : 1-d.step u/ℓ₀ = s₀/ℓ₀ := by rw [radius,sub_div,div_self hl.ne']
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh ha.le) (show 0 ≤ (1+k*r)^6 by positivity))
  ring

def weight (u : Dir) : ℝ := |(d.wallDiff u).det|

theorem chart_input (hs : ContDiffAt ℝ 1 (d.coordinateMap u) a₀)
    (hp : 0 < d.weight u) : Nonempty (MetricVolume.Charts (Space 6) d.project u (d.weight u)) := by
  let L := d.wallDiff u
  have hd : L.det ≠ 0 := abs_pos.mp hp
  let T := (LinearMap.equivOfDetNeZero L.toLinearMap hd).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt (d.coordinateMap u) (T : Space 6 →L[ℝ] Space 6) a₀ :=
    hs.hasStrictFDerivAt le_rfl
  exact ⟨⟨P₀,(E₀).dst (d.project u),T,(E₀).src_mem u,(E₀).dst_mem _,(E₀).source_orth _,
    (E₀).target_orth _,ht,rfl⟩⟩

end Level

end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## SliceJacobian -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 真实等深面投影的行列式下界、积分比较及截面构造。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY19 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)

variable {q : (I7).boundary M} {b : WallTube q} {A : ℝ}

local notation "φ₀" => extChartAt I7 (q:M)
local notation "L₀" => liftAt I7 (q:M) (d.point u)
local notation "D₁" => d.surfaceDiff u (q:M)
local notation "v₀" => b.d.normalField (extChartAt I7 (q:M) (d.point u))
variable (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)

include hcont in
theorem lower_det (hu : u ∈ R₀) (hp : b.Patch A k y₀) (hr : RicciSign I7 M) :
    let e := radialSolution hc c p u hu.1
    (1+k*r)^6 * ((e.v.J s₀).det/d.rate u) ≤ d.weight u := by
  intro e
  haveI : FiniteDimensional ℝ (TangentSpace I7 y₀) :=
    FiniteDimensional.of_injective (coframe I7 y₀).toLinearEquiv.toLinearMap (coframe I7 y₀).injective
  have hd : Module.finrank ℝ (TangentSpace I7 y₀) = 7 :=
    (coframe I7 y₀).toLinearEquiv.finrank_eq.trans (by simp)
  obtain ⟨U,L,hs,hL,hi,_⟩ := polarAt_origin hc c p
  let Z := (L₀).comp D₁
  let N := -L₀ v₀
  let W := rotation hc c p u hu.1 L
  have hw : Wᵀ * W = 1 := rotation_orth hc c p u hu.1 hs hL hi
  obtain ⟨hn,ha,hz⟩ := d.angle_projection u hu hp
  have ht : 0 < d.rate u := (d.step_spec u hu).pos
  have hJ : 0 ≤ (e.v.J s₀).det := (d.density u hr hu).1.le
  have hfac : 0 ≤ 1+k*r := add_nonneg zero_le_one (mul_nonneg d.curvature.1.le d.positive.le)
  have hE : ∀ v, (1+k*r)^2 * ‖Z v‖^2 ≤ ‖d.wallDiff u v‖^2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq,show Z v = L₀ (D₁ v) from rfl,d.lift_pair u hp]
    exact (d.projection_diff u hcont hu hp).2 v
  have hj : ∀ i j : Fin 6, inner ℝ (Z (axis j)) (e.vec i.succ s₀) = (e.v.J s₀ * W) i j :=
    d.component u hu hp hs hL hi
  exact slice_projection (E:=TangentSpace I7 y₀) (B:=fun i => e.vec i s₀) (N:=N) hd
    (e.ortho _ (Ioo_subset_Icc_self (d.radius_mem u hu))) hn Z hz ha hw ht hj hJ hfac hE

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY20 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

def jac (v : Dir) := (R₀).indicator d.weight v

theorem jac_on (hu : u ∈ R₀) : d.jac u = d.weight u :=
  Set.indicator_of_mem hu _

theorem jac_nonneg (v : Dir) : 0 ≤ d.jac v := by
  by_cases h : v ∈ R₀
  · rw [d.jac_on v h];exact abs_nonneg _
  · rw [jac,Set.indicator_of_notMem h]

variable [MeasurableSpace M] [BorelSpace M]

theorem change (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)
    (hh : ∀ v ∈ R₀, ContDiffAt ℝ 1 (d.coordinateMap v) ((E₀).src v v) ∧ 0 < d.weight v) :
    MetricVolume.RegularMap (Space 6) d.project d.jac R₀ := by
  have ho := selected_open hc c p K r
  have hf : ContinuousOn d.project R₀ :=
    fun v hv => (d.project_cont v hcont hv).continuousWithinAt
  have hp : ∀ v ∈ R₀, 0 < d.jac v := fun v hv => (hh v hv).2.trans_eq (d.jac_on v hv).symm
  have hs : ∀ v ∈ R₀, Nonempty (MetricVolume.Charts (Space 6) d.project v (d.jac v)) := by
    intro v hv
    rw [d.jac_on v hv]
    exact d.chart_input v (hh v hv).1 (hh v hv).2
  refine ⟨ho,fun _ hv => Set.indicator_of_notMem hv _,hp,⟨p,?_⟩,
    MetricVolume.weight_of_charts ho hf hp hs,hf,d.project_inj,hs⟩
  intro v hv
  rw [project,dif_neg hv]

end Level

end ExitCoordinates
end BoundaryArea.Seven
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonTwoY21 : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

local notation "P₀" => ExitCoordinates.src (naturalCoordinates hc c) u
local notation "a₀" => ExitCoordinates.src (naturalCoordinates hc c) u u
local notation "s₀" => d.radius u
local notation "y₀" => d.point u
local notation "z₀" => d.radius u • (u:Space 7)
variable (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)

include hcont in
theorem weight_estimate (hr : RicciSign I7 M) (hu : u ∈ R₀) :
    ContDiffAt ℝ 1 (d.coordinateMap u) a₀ ∧ 0 < d.weight u ∧
    Hit |(D₀ p u).det| ℓ₀ β₀ r k K (d.weight u) (d.step u) (d.rate u) := by
  obtain ⟨q,b,A,hp⟩ := d.local_patch u hu
  have hs := d.step_spec u hu
  have hd := d.lower_det u hcont hu hp hr
  have hk := d.curvature.1
  have h₀ := d.positive
  have ha : 0 < d.rate u := hs.pos
  obtain ⟨hj,hb⟩ := d.density u hr hu
  have hw : 0 < d.weight u :=
    (mul_pos (pow_pos (by positivity : 0 < 1+k*r) 6) (div_pos hj ha)).trans_le hd
  exact ⟨(d.projection_diff u hcont hu hp).1,hw,hs.step,ha,hs.near,hs.depth,
    hs.quadratic,hs.angle,hb.trans hd⟩
end Level
end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## Bounds -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonFootDist : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

/-- 弦上回退的时间与足点距离。这个估计对整族短弦一致。 -/
theorem distance_bounds (hu : u ∈ R₀) :
    ℓ₀ - d.step u ≤ footDistance hc c p u (d.step u) + r ∧
    footDistance hc c p u (d.step u) ≤ ℓ₀ - d.step u + r := by
  have hs := d.step_spec u hu
  have hl : 0 < ℓ₀ := (d.profile u hu.1).length
  have h₁ : (Γ₀) ℓ₀ = (p:M) := by rw [backChord,sub_self,zero_smul,(A₀).origin]
  have ht : dist (p:M) (d.point u) = ℓ₀ - d.step u := by
    have he := (back_data hc c p u hu.1).1 _ (right_mem_Icc.mpr hl.le) _
      (Ioo_subset_Icc_self hs.step)
    rw [h₁,abs_of_pos (sub_pos.mpr hs.step.2)] at he
    exact he
  have hd : dist (footM (d.point u)) (d.point u) = r := hs.target
  change ℓ₀ - d.step u ≤ dist (p:M) (footM (d.point u)) + r ∧
    dist (p:M) (footM (d.point u)) ≤ ℓ₀ - d.step u + r
  have ha := dist_triangle (p:M) (footM (d.point u)) (d.point u)
  have hc' := dist_triangle (p:M) (d.point u) (footM (d.point u))
  have hb := dist_comm (d.point u) (footM (d.point u))
  constructor <;> linarith only [ht,hd,ha,hc',hb]

theorem foot_distance_eq (hu : u ∈ R₀) :
    2*half (p,d.project u) = footDistance hc c p u (d.step u) := by
  rw [Shot.length_eq,d.project_eq u hu]
  rfl

end Level
end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## MassBound -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonColored : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

namespace Level
variable {hc c p} {K k r : ℝ} (d : Level hc c p K k r)
local notation "R₀" => selected hc c p K r

def weightedJac (v : Dir) := Collar.weight (2*half (p,d.project v)) * d.jac v

theorem weightedJac_nonneg (v : Dir) : 0 ≤ d.weightedJac v :=
  mul_nonneg (weight_pos _).le (d.jac_nonneg v)

variable [MeasurableSpace M] [BorelSpace M]

theorem weighted_mass_bound
    (hcont : ∀ y : M, footM y ∈ (I7).boundary M → depthM y = r → ContinuousAt footM y)
    (hr : RicciSign I7 M)
    (hi : Integrable (fun v => Collar.weight (2*half (p,X₀ v)) * |(D₀ p v).det|)
      (Angle.directions 6 c)) :
    Measurable d.weightedJac ∧ Integrable d.weightedJac (Angle.directions 6 c) ∧
      (∫ v, d.weightedJac v ∂Angle.directions 6 c) ≤
        ∫ v, Collar.weight (2*half (p,X₀ v)) * |(D₀ p v).det| ∂Angle.directions 6 c := by
  have hj := d.change hcont (fun v hv => ⟨(d.weight_estimate v hcont hr hv).1,
    (d.weight_estimate v hcont hr hv).2.1⟩)
  let W := fun y : (I7).boundary M => Collar.weight (2*half (p,y))
  have hm : Measurable W := by
    have h : Measurable (fun y : (I7).boundary M => 2*half (p,y)) := by unfold half; fun_prop
    exact weight_measurable.comp h
  have hF := (E₀).actual_map hc c p
  have he := hj.differential.change.image (m:=6) (by simp [Space]) hj.mx hj.mw.ennreal_ofReal
  refine ⟨(hm.comp hj.mx).mul hj.mw,?_⟩
  exact Collar.weighted_mass (W:=W) (F:=X₀) (G:=d.project) (μ:=Angle.directions 6 c)
    Measure.restrict_le_self hm (fun _ => (weight_pos _).le)
    hF.mx hF.mw (fun _ => abs_nonneg _) (exit_formula7 hc c p) hi
    hj.mx hj.mw d.jac_nonneg he

end Level
end ExitCoordinates
end BoundaryArea.Seven
end
end

/-! ## FinalSlices -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Seven
open LC Intrinsic Rigidity Angle Radial
local notation "I7" => modelWithCornersEuclideanHalfSpace 7
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 7) M] [IsManifold I7 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I7 y)]
    [IsContMDiffRiemannianBundle I7 3 (Space 7) (fun y : M => TangentSpace I7 y)]

    [IsRiemannianManifold I7 M]

variable [CompactSpace M]
local instance comparisonWeighted : IsContMDiffRiemannianBundle I7 2 (Space 7)
    (fun y : M => TangentSpace I7 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height7.boundaryForm M).lower 1) (c : Dir) (p : (I7).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

local notation "E₀" => naturalCoordinates hc c
namespace ExitCoordinates
variable (u : Dir)

open ExitProjection

variable (h : u ∈ regularDirs (exitMatrix hc c) p)

local notation "ℓ₀" => (2*half (p,X₀ u))
local notation "J₀" => radialSolution hc c p u h


open ExitProjection

open Collar
local notation "Γ₀" => backChord hc c p u
local notation "β₀" => b₀ (p,X₀ u)

variable [MeasurableSpace M] [BorelSpace M]

theorem inner_slices (hr : RicciSign I7 M) : innerSlices hc c p := by
  obtain ⟨K,hK,hh,h⟩ := levels hc c p hr
  haveI := dim_seven
  haveI := dir_finite (m:=6) c
  have hF := (E₀).actual_map hc c p
  let L := fun v => 2*half (p,X₀ v)
  let D := fun v => |(D₀ p v).det|
  let β := fun v => b₀ (p,X₀ v)
  have hL : Measurable L := by
    have h₀ : Measurable (fun y : (I7).boundary M => 2*half (p,y)) := by
      unfold half
      fun_prop
    exact h₀.comp hF.mx
  have hs : ∀ v, 0 < D v → L v ≤ K*β v := fun v hv => hh v (abs_pos.mp hv)
  have hi : Integrable (fun v => Collar.weight (L v) * D v) (Angle.directions 6 c) := by
    apply weighted_integrable (b:=β) hK hF.mw hL (fun _ => abs_nonneg _) _ hs
    intro v hv
    obtain ⟨hl,hb,hu,hj,_⟩ := density_inward hc c p v (abs_pos.mp hv) hr
    exact ⟨hl,hb,hu,hj⟩
  refine ⟨K,hK,footDistance hc c p,hs,fun v hv => foot_slope hc c p v (abs_pos.mp hv),
    (weight_measurable.comp hL).mul hF.mw,hi,?_⟩
  intro k hk
  filter_upwards [foot_continuous hc,h k hk] with r hcont hr'
  obtain ⟨d⟩ := hr'
  obtain ⟨hm,hi',he⟩ := d.weighted_mass_bound hcont hr hi
  refine ⟨d.weightedJac,hm,hi',he,?_⟩
  intro v
  refine ⟨d.weightedJac_nonneg v,?_⟩
  intro hd hl
  have hv : v ∈ selected hc c p K r :=
    ⟨abs_pos.mp hd,by linarith only [hl,mul_pos hK d.positive]⟩
  obtain ⟨h₀,hb,hu,_⟩ := density_inward hc c p v hv.1 hr
  have ht := d.step_spec v hv
  obtain ⟨ha,hc'⟩ := d.distance_bounds v hv
  obtain ⟨hp,hz⟩ := hit_distance h₀ hb hu (hh v hv.1) d.positive hl ht.step.1 ht.near ht.depth ha hc'
  refine ⟨d.step v,d.rate v,d.weight v,(d.weight_estimate v hcont hr hv).2.2,
    (d.weight_estimate v hcont hr hv).2.1.le,hp,hz,?_⟩
  unfold Level.weightedJac
  rw [d.foot_distance_eq v hv,d.jac_on v hv]

end ExitCoordinates
end BoundaryArea.Seven
end
end
