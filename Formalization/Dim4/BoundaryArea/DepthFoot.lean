import BoundaryArea.DepthDistance

/-! 法向路径的长度估计、最近点唯一性、跨图识别及等深截面上垂足映射的单射性。 -/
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

local instance comparisonTwoU3 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem segment_control : ∀ᶠ w in 𝓝 (x₀,(0:ℝ)), height4.h w.1 = 0 → 0 ≤ w.2 →
    ∀ t ∈ Icc (0:ℝ) 1,
      let z := (w.1,t*w.2)
      b.d.c z ∈ (φ).target ∧ ContDiffAt ℝ 2 b.d.c z ∧
      metricIn I4 (p:M) (b.d.c z) (partialD (Fermi.timeDir (Space 4)) b.d.c z)
        (partialD (Fermi.timeDir (Space 4)) b.d.c z) = 1 := by
  have ht : ∀ᶠ y in 𝓝 x₀, y ∈ range I4 → y ∈ (φ).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr
      (extChartAt_target_mem_nhdsWithin (I:=I4) (p:M)))
  have hs := strip (b.d.normal.and (b.d.left.and ((speed_one b.d.normal b.d.hh).and
    (b.d.path_limit.eventually (ht.and b.d.sign)))))
  filter_upwards [hs] with w hw
  intro hh hr t h
  obtain ⟨hn,hl,hg,ha,hb⟩ := hw (t*w.2) (by
    rw [abs_of_nonneg (mul_nonneg h.1 hr),abs_of_nonneg hr]
    exact mul_le_of_le_one_left hr h.2)
  have hj : b.d.c (w.1,t*w.2) ∈ range I4 := by
    rw [height4.model]
    apply hb.1.mpr
    rw [Tube.depth,hl hh]
    exact mul_nonneg h.1 hr
  refine ⟨ha hj,hn.smooth,?_⟩
  rw [← b.ext hj]
  exact hg

variable [IsRiemannianManifold I4 M]

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem short_path : ∀ᶠ w in 𝓝 (x₀,(0:ℝ)), height4.h w.1 = 0 → 0 ≤ w.2 →
    w.1 ∈ (φ).target ∧ dist ((φ).symm w.1) ((φ).symm (b.d.c w)) ≤ w.2 := by
  filter_upwards [b.segment_control,b.d.normal] with w hw hn
  intro hh hr
  let l := fun t : ℝ => (w.1,t*w.2)
  let c := b.d.c ∘ l
  have hc (t : ℝ) : ContDiffAt ℝ 2 l t := by unfold l;fun_prop
  have h₀ : c 0 = w.1 := by simpa [c,l] using hn.start
  have h₁ : c 1 = b.d.c w := by simp [c,l]
  have hm : MapsTo c (Icc 0 1) (φ).target := fun t ht => (hw hh hr t ht).1
  refine ⟨h₀ ▸ hm (left_mem_Icc.mpr zero_le_one),?_⟩
  have ht : dist ((φ).symm (c 0)) ((φ).symm (c 1)) ≤ w.2 := by
    apply travel_bound hr _ hm
    · intro t h
      have hl : HasDerivAt l (w.2 • Fermi.timeDir (Space 4)) t := by
        simpa [l,Fermi.timeDir] using (hasDerivAt_const t w.1).prodMk ((hasDerivAt_id' t).mul_const w.2)
      obtain ⟨_,hs,he⟩ := hw hh hr t (Ioo_subset_Icc_self h)
      have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl
      change metricIn I4 (p:M) (b.d.c (l t)) (deriv (b.d.c ∘ l) t) (deriv (b.d.c ∘ l) t) ≤ _
      rw [hd.deriv,map_smul,map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold partialD at he
      simp only [l,he,mul_one,sq,le_refl]
    · intro t h
      exact (((hw hh hr t h).2.1.comp t (f:=l) (hc t)).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffWithinAt
  rwa [h₀,h₁] at ht

end WallTube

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

local instance comparisonTwoU4 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem continuous_depth : ContinuousAt b.r (p:M) :=
  b.d.depth_smooth.continuousAt.tendsto.comp (continuousAt_extChartAt (I:=I4) (p:M)).tendsto

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem center_zero : b.r (p:M) = 0 := b.d.depth_center

variable [IsRiemannianManifold I4 M]

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem path : ∀ᶠ y in 𝓝 (p:M),
    b.base y ∈ (I4).boundary M ∧ φ (b.base y) = b.z y ∧ dist (b.base y) y ≤ b.r y := by
  have ht := continuousAt_extChartAt (I:=I4) (p:M)
  filter_upwards [ht.eventually b.d.sign,ht.eventually b.d.right,ht.eventually
    (b.d.limit.eventually b.short_path),extChartAt_source_mem_nhds (I:=I4) (p:M)] with y hs hr hw hy
  have hh : φ y ∈ range I4 := mem_range_self _
  rw [height4.model] at hh
  obtain ⟨ha,hb⟩ := hw hr.2 (hs.1.mp hh)
  have ht' : b.z y ∈ (φ).target := ha
  have he : φ (b.base y) = b.z y := (φ).right_inv ht'
  rw [hr.1,(φ).left_inv hy] at hb
  refine ⟨?_,he,hb⟩
  apply (wall_chart ((φ).map_target ht')).mpr
  change height4.h (φ (b.base y)) = 0
  rw [he]
  exact hr.2

variable [CompactSpace M]

theorem nearest_test (hc : (height4.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), ∀ q ∈ (I4).boundary M, dist q y ≤ b.r y →
      dist q y = b.r y ∧ q = b.base y := by
  obtain ⟨ε,hε,hg⟩ := eventually_nhds_iff_ball.mp b.good
  have hr : Tendsto b.r (𝓝 (p:M)) (𝓝 0) := by simpa only [b.center_zero] using b.continuous_depth.tendsto
  filter_upwards [ball_mem_nhds (p:M) (half_pos hε),hr.eventually (eventually_lt_nhds (half_pos hε)),b.good]
    with y hy h₀ hh
  intro q hq hd
  rcases eq_or_ne q y with he|he
  · subst q
    obtain ⟨a,k⟩ := hh.wall hq
    exact ⟨by rw [a,dist_self],by rw [base,k,(φ).left_inv hh.src]⟩
  obtain ⟨γ,ha,hb,hu,hi⟩ := unit_segment (wall_short hc) he
  have hm (s) (hs : s ∈ Icc 0 (dist q y)) : b.Good (γ s) := by
    apply hg
    have hd' : dist (γ s) y = dist q y - s := by
      have e := hu _ (right_mem_Icc.mpr dist_nonneg) s hs
      rwa [hb,dist_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)] at e
    change dist (γ s) (p:M) < ε
    change dist y (p:M) < ε/2 at hy
    linarith [dist_triangle (γ s) y (p:M),hs.1]
  have htest := b.shortest (dist_pos.mpr he) hu hi (by rwa [ha]) hm
  have hsrc := (hm 0 (left_mem_Icc.mpr dist_nonneg)).src
  rw [ha,hb] at htest
  rw [ha] at hsrc
  have heq := hd.antisymm htest.1
  exact ⟨heq,by rw [base,htest.2 heq.symm,(φ).left_inv hsrc]⟩

end WallTube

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

local instance comparisonTwoU5 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

open Classical in
def footM (y : M) : M :=
  if h : ∃ q ∈ (I4).boundary M, ∀ z ∈ (I4).boundary M, dist q y ≤ dist z y
  then h.choose else y

def depthM (y : M) := dist (footM y) y

namespace WallTube
variable {p : (I4).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I4 (p:M)
local notation "x₀" => extChartAt I4 (p:M) (p:M)

variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem identify (hc : (height4.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), footM y = b.base y ∧ footM y ∈ (I4).boundary M ∧
      φ (footM y) = b.z y ∧ depthM y = b.r y := by
  filter_upwards [b.path,b.nearest_test hc] with y hp hn
  have he : ∃ q ∈ (I4).boundary M, ∀ z ∈ (I4).boundary M, dist q y ≤ dist z y := by
    refine ⟨b.base y,hp.1,fun z hz => ?_⟩
    rcases le_total (dist z y) (b.r y) with h|h
    · rw [(hn z hz h).2]
    · exact hp.2.2.trans h
  have ha := he.choose_spec
  have hh := hn he.choose ha.1 ((ha.2 _ hp.1).trans hp.2.2)
  have hf : footM y = he.choose := by unfold footM;rw [dif_pos he]
  rw [depthM,hf,hh.2]
  exact ⟨rfl,hp.1,hp.2.1,(hn _ hp.1 hp.2.2).1⟩

theorem recover (hc : (height4.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), (φ).symm (b.d.c (φ (footM y),depthM y)) = y := by
  filter_upwards [b.identify hc,(continuousAt_extChartAt (I:=I4) (p:M)).eventually b.d.right,
    b.good] with y he hr hg
  rw [he.2.2.1,he.2.2.2]
  exact (congrArg (φ).symm hr.1).trans ((φ).left_inv hg.src)
end WallTube

omit [RiemannianBundle (fun y : M => TangentSpace I4 y)]
  [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem uniform_collar [CompactSpace M] {ι : Type*} {P : ι → M → Prop}
    (h : ∀ q : (I4).boundary M, ∃ i, ∀ᶠ y in 𝓝 (q:M), P i y) :
    ∃ δ > 0, ∀ q ∈ (I4).boundary M, ∃ i, ∀ y ∈ ball q δ, P i y := by
  have hc : IsCompact ((I4).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (open_inside I4 M).isClosed_compl.isCompact
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ (I4).boundary M, ∃ i, ∀ y ∈ ball q r, P i y := by
    apply hc.eventually_forall_of_forall_eventually
    intro q hq
    obtain ⟨i,hi⟩ := h ⟨q,hq⟩
    obtain ⟨ε,hε,he⟩ := eventually_nhds_iff_ball.mp hi
    have hj : ContinuousAt (fun z : ℝ × M => z.1 + dist z.2 q) (0,q) := by fun_prop
    filter_upwards [hj.eventually (eventually_lt_nhds
      (show (0:ℝ)+dist q q < ε by simpa using hε))] with z hz
    refine ⟨i,fun y hy => he y ?_⟩
    exact (dist_triangle y z.2 q).trans_lt ((add_lt_add_right (mem_ball.mp hy) _).trans hz)
  exact (ht.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) |>.and
    self_mem_nhdsWithin).exists.imp fun r ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩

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

local instance comparisonTwoU6 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

variable [IsRiemannianManifold I4 M] [CompactSpace M]

theorem collar_injective (hc : (height4.boundaryForm M).lower 1) :
    ∃ δ > 0, ∀ y z : M, footM y ∈ (I4).boundary M → depthM y < δ →
      footM y = footM z → depthM y = depthM z → y = z := by
  let P := fun (i : M × ℝ → M) (y : M) => i (footM y,depthM y) = y
  have h (p : (I4).boundary M) : ∃ i, ∀ᶠ y in 𝓝 (p:M), P i y := by
    obtain ⟨b⟩ := wall_tube hc p
    let φ := extChartAt I4 (p:M)
    exact ⟨fun a => φ.symm (b.d.c (φ a.1,a.2)),b.recover hc⟩
  obtain ⟨δ,hδ,H⟩ := uniform_collar (P:=P) h
  refine ⟨δ,hδ,?_⟩
  intro y z hy hr he hh
  obtain ⟨i,hi⟩ := H _ hy
  have h₁ : i (footM y,depthM y) = y := hi y (by rw [mem_ball,dist_comm];exact hr)
  have h₂ : i (footM z,depthM z) = z :=
    hi z (by rw [mem_ball,dist_comm,he];exact hh.symm.trans_lt hr)
  rw [he,hh] at h₁
  exact h₁.symm.trans h₂

end BoundaryArea.Four
end
