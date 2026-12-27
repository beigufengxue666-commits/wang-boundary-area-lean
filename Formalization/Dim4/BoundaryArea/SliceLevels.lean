import BoundaryArea.SliceProjection

/-! 构造等深截面及投影映射。由最短弦的不分叉与等深面垂足唯一性得到单射性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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

variable [CompactSpace M]
local instance comparisonTwoY1 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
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
  chart : ∀ q ∈ (I4).boundary M, ∀ y ∈ ball q δ,
    ∃ z : (I4).boundary M, ∃ b : WallTube z, ∃ A : ℝ, b.Patch A k y
  inject : ∀ y z : M, footM y ∈ (I4).boundary M → depthM y = r →
      footM y = footM z → depthM z = r → y = z

include h in
theorem regular_profile (hr : RicciSign I4 M) {B k δ : ℝ} (hB : 0 < B) (hk : 0 < k)
    (hδ : 0 < δ) (hd : ∀ {γ : ℝ → M} {L : ℝ}, 0 < L → UnitSegment γ L →
      MapsTo γ (Ioo 0 L) ((I4).interior M) → γ 0 ∈ (I4).boundary M →
      ∀ s ∈ Icc 0 L, s < δ → DepthAt (depthM ∘ γ) L B k s) :
    Profile (depthM ∘ (Γ₀)) ℓ₀ β₀ B k δ := by
  obtain ⟨hl,hb,hu,_⟩ := density_inward hc c p u h hr
  obtain ⟨hst,hv⟩ := back_start hc c p u h
  obtain ⟨hs,hi,he⟩ := back_data hc c p u h
  exact ⟨hl,hb,hu,hB,hk,hδ,hst,hv,hd hl hs hi (by rw [he];exact (X₀ u).property)⟩

theorem levels (hr : RicciSign I4 M) :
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
end BoundaryArea.Four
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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoY2 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]

theorem segment_prefix {η : ℝ → M} {T : ℝ} (hT : 0 < T) (hL : T < L)
    (hg : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I4).interior M))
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
  have hback : MapsTo (fun s => γ (L-s)) (Ioo 0 L) ((I4).interior M) :=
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

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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

variable [CompactSpace M]
local instance comparisonTwoY3 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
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
    (he : (A₀).F (s • (u:Space 4)) = (A₀).F (t • (v:Space 4))) : u = v := by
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
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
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

variable [CompactSpace M]
local instance comparisonTwoY4 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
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
def point (v : Dir) := (A₀).F (d.radius v • (v:Space 4))
def rate (v : Dir) := depthRate (backChord hc c p v) (2*half (p,X₀ v)) (d.step v)

theorem step_spec (hu : u ∈ R₀) :
    Crossing (depthM ∘ (Γ₀)) ℓ₀ β₀ k d.δ K r (d.step u) := by
  rw [step,dif_pos hu]
  exact (d.crossing u hu).choose_spec

theorem radius_mem (hu : u ∈ R₀) : d.radius u ∈ Ioo 0 ℓ₀ :=
  ⟨sub_pos.mpr (d.step_spec u hu).step.2,sub_lt_self _ (d.step_spec u hu).step.1⟩

theorem local_patch (hu : u ∈ R₀) :
    ∃ z : (I4).boundary M, ∃ b : WallTube z, ∃ A : ℝ, b.Patch A k (d.point u) := by
  obtain ⟨hs,_,hw⟩ := back_data hc c p u hu.1
  have ht := d.step_spec u hu
  apply d.chart (X₀ u) (X₀ u).property
  have he := hs _ (Ioo_subset_Icc_self ht.step) _ (left_mem_Icc.mpr (d.profile u hu.1).length.le)
  rw [hw,sub_zero,abs_of_pos ht.step.1] at he
  exact mem_ball.mpr (he.trans_lt ht.small)

theorem wall (hu : u ∈ R₀) : footM (d.point u) ∈ (I4).boundary M := by
  obtain ⟨_,_,_,hp⟩ := d.local_patch u hu
  exact hp.foot_wall

open Classical in
def project (v : Dir) : (I4).boundary M := if h : v ∈ R₀ then ⟨_,d.wall v h⟩ else p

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
end BoundaryArea.Four
end
