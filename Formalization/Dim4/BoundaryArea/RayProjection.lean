import BoundaryArea.ExitColumns

/-! 反向弦的法向符号、起点换基、开弦变分公式的单侧极限及局部相空间 Jacobi 方程。 -/
noncomputable section
set_option maxHeartbeats 330000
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
local instance lastFrameTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

include h in
theorem at_exit : (fun s : ℝ => (A₀).F (s • (u:Space 4))) ℓ₀ = (X₀ u:M) := by
  rw [Shot.length_eq]
  exact ((E₀).actual_hit hc c p h).2.2

def finalAxes (i : Fin 4) : TangentSpace I4 (X₀ u:M) :=
  atPoint (at_exit hc c p u h) ((J₀).vec i ℓ₀)

theorem final_orth : Orthonormal ℝ (finalAxes hc c p u h) :=
  atPoint_orth (b:=fun i => (J₀).vec i ℓ₀) (at_exit hc c p u h)
    ((J₀).ortho _ (right_mem_Icc.mpr (J₀).length.le))

theorem at_origin : (fun s : ℝ => (A₀).F (s • (u:Space 4))) 0 = (p:M) := by simp only [zero_smul,(A₀).origin]

def firstAxes (i : Fin 4) : TangentSpace I4 (p:M) :=
  atPoint (at_origin hc c p u) ((J₀).vec i 0)

theorem first_orth : Orthonormal ℝ (firstAxes hc c p u h) :=
  atPoint_orth (b:=fun i => (J₀).vec i 0) (at_origin hc c p u)
    ((J₀).ortho _ (left_mem_Icc.mpr (J₀).length.le))

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance originRotTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 极坐标在零点的导数。 -/
def startVector (L : Space 4 ≃L[ℝ] Space 4) (a : Space 4) : TangentSpace I4 (p:M) :=
  (coframe I4 (p:M)).symm (L a)

def startColumns (L : Space 4 ≃L[ℝ] Space 4) (i : Fin 3) :=
  startVector p L ((E₀).S u (axis i))

def rotation (L : Space 4 ≃L[ℝ] Space 4) :=
  columns (firstAxes hc c p u h) (startColumns hc c p u L)

theorem rotation_orth {B : Space 4 → Space 4} {L : Space 4 ≃L[ℝ] Space 4}
    (hs : Seed I4 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0)
    (hi : ∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    (rotation hc c p u h L)ᵀ * rotation hc c p u h L = 1 := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I4 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I4 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  apply startOrth (Height.tangent_dim I4 (p:M)) (first_orth hc c p u h)
  · intro j
    unfold startColumns
    rw [hr,hv,(E₀).S_normal]
  · apply orthonormal_iff_ite.mpr
    intro i j
    unfold startColumns
    rw [hv,(E₀).S_inner,orthonormal_iff_ite.mp axis_orth]
end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance reverseCosTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem final_cosine (origin : WithOrigin c (polarAt hc c (X₀ u))) :
    inner ℝ (finalAxes hc c p u h 0) (terminalBasis (X₀ u) 0) = b₀ (p,X₀ u) := by
  let x := X₀ u
  let l := ℓ₀
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  obtain ⟨B,L,hs,hd,_,ha⟩ := origin
  obtain ⟨hv,he⟩ := reversed_path hc c p u h
  have hl : 0 < l := (J₀).length
  have hz : l • (v:Space 4) ∈ Q.toFlow.D := by
    have hh := hv.2.1
    rw [show dist (x:M) (p:M) = l by unfold l; rw [Shot.length_eq]; exact dist_comm _ _] at hh
    exact hh
  have h₁ := initial_chart (A:=Q) (θ:=v) hs hd hl hz
  have hm : derivWithin (extChartAt I4 (x:M) ∘ (fun s : ℝ => (A₀).F (s • (u:Space 4)))) (Icc 0 l) l = - L v := by
    apply backwards_derivative hl h₁
    intro t ht
    exact congrArg (extChartAt I4 (x:M)) (he t ht)
  change inner ℝ (atPoint (at_exit hc c p u h) ((J₀).vec 0 l)) (height4.normal (x:M)) =
    inner ℝ (v:Space 4) (c:Space 4)
  rw [real_inner_comm (height4.normal _),height4.normal_inner,(J₀).tangent,
    (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=l) (S:=Icc 0 ℓ₀) (at_exit hc c p u h)).trans hm,map_neg,mul_neg,neg_neg,ha]
end ExitCoordinates
end BoundaryArea.Four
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

theorem last_radial {D : Set E} {B G : E → F} {u : E} (hl : 0 < L)
    (hD : ∀ s ∈ Icc 0 L, s • u ∈ D)
    (hc : ContDiffAt ℝ 1 B (L • u)) (he : G =ᶠ[𝓝[D] (L • u)] B) :
    derivWithin (fun t : ℝ => G (t • u)) (Icc 0 L) L = fderiv ℝ B (L • u) u := by
  have hv : HasDerivAt (fun t : ℝ => t • u) u L := by
    simpa only [one_smul] using (hasDerivAt_id' L).smul_const u
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[Icc 0 L] L) (𝓝[D] (L • u)) :=
    hv.continuousAt.continuousWithinAt.tendsto_nhdsWithin hD
  have hf : (fun t : ℝ => G (t • u)) =ᶠ[𝓝[Icc 0 L] L] B ∘ (fun t : ℝ => t • u) :=
    ht.eventually he
  have hm := right_mem_Icc.mpr hl.le
  exact (((hc.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ hv).hasDerivWithinAt.congr_of_eventuallyEq
    hf (hf.eq_of_nhdsWithin hm)).derivWithin (uniqueDiffOn_Icc hl L hm)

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

namespace ExitCoordinates
variable {x y : M}

omit [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem atPoint_components {γ : ℝ → M} {t : ℝ} (h : γ t = y)
    (V : ∀ s, TangentSpace I4 (γ s)) :
    coframe I4 y (atPoint h (V t)) = alongChart I4 γ y V t := by
  subst y
  apply (coframe I4 (γ t)).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have ht := in_triv (mem_extChartAt_source (I:=I4) (γ t))
  exact ((trivAt I4 (γ t)).symmL_continuousLinearMapAt (R:=ℝ) ht (V t)).symm

end ExitCoordinates
end BoundaryArea.Four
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

theorem constant_on_segment {f : ℝ → ℝ} (hl : 0 < L) (hc : Continuous f)
    (hf : ∀ t ∈ Ioo 0 L, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    f t = f 0 := by
  have hm : (0:ℝ) ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne]; exact left_mem_Icc.mpr hl.le
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds (x:=f t)) (hc.continuousWithinAt (x:=0) (s:=Ioo 0 L)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hf r hr).deriv) ht hs

theorem jacobi_of_zero (v : Variation m L) (hl : 0 < L)
    (hk : ∀ t ∈ Ioo 0 L, v.K t = 0) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    v.J s = s • (1 : Mat m) := by
  ext i j
  have hv (t) (ht : t ∈ Ioo 0 L) : v.V t i j = (1 : Mat m) i j := by
    have he := constant_on_segment (f:=fun r => v.V r i j) hl
      (continuous_iff_continuousAt.mpr fun r => (v.dV r i j).continuousAt)
      (fun r hr => by
        have h := v.dV r i j
        rw [v.ode r (Ioo_subset_Icc_self hr),hk r hr,Matrix.zero_mul,neg_zero] at h
        exact h) ht
    dsimp only at he
    rwa [v.speed] at he
  have he := constant_on_segment (f:=fun r => v.J r i j - r * (1 : Mat m) i j) hl
    ((continuous_iff_continuousAt.mpr fun r => (v.dJ r i j).continuousAt).sub
      (continuous_id.mul continuous_const))
    (fun r hr => by
      have h := (v.dJ r i j).sub ((hasDerivAt_id' r).mul_const ((1 : Mat m) i j))
      rw [one_mul,hv r hr,sub_self] at h
      exact h) hs
  dsimp only at he
  rw [v.zero,zero_mul,sub_zero,Matrix.zero_apply,sub_eq_zero] at he
  exact he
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

open scoped NNReal
open MetricVolume
variable {X : Type*} [MetricSpace X] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : X → E} {Q : X → F} {x : X}

/-- 只在最短向量域内相等的局部延拓，在端点只沿开弦取极限。 -/
theorem radial_limit {D : Set E} {B G : E → F} {u a : E} {Y : ℝ → F}
    (hl : 0 < L)
    (hc : ContDiffAt ℝ 1 B (L • u)) (he : G =ᶠ[𝓝[D] (L • u)] B)
    (hy : ContinuousWithinAt Y (Icc 0 L) L)
    (hi : ∀ᶠ s in 𝓝[Ioo 0 L] L, DifferentiableAt ℝ B (s • u) →
      G =ᶠ[𝓝[D] (s • u)] B → fderiv ℝ B (s • u) (s • a) = Y s) :
    fderiv ℝ B (L • u) (L • a) = Y L := by
  have hm : L ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne]; exact right_mem_Icc.mpr hl.le
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  have ht : ContinuousAt (fun s : ℝ => s • u) L := continuousAt_id.smul continuousAt_const
  have hb : ContinuousAt (fderiv ℝ B) ((fun s : ℝ => s • u) L) := (hc.fderiv_right (by norm_num : (0:WithTop ℕ∞)+1 ≤ 1)).continuousAt
  have hv : ContinuousAt (fun s => fderiv ℝ B (s • u) (s • a)) L :=
    (hb.comp (f:=fun s : ℝ => s • u) ht).clm_apply (continuousAt_id.smul continuousAt_const)
  refine tendsto_nhds_unique_of_eventuallyEq (hv.continuousWithinAt (s:=Ioo 0 L))
    (hy.mono Ioo_subset_Icc_self) ?_
  have hg := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (ht.eventually hg),
    mem_nhdsWithin_of_mem_nhds (ht.eventually (hc.eventually (by norm_num)))] with s hs hs' hd
  exact hs (hd.differentiableAt le_rfl) (eventually_nhdsWithin_iff.mpr hs')
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance projectionEndTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (L : Space 4 ≃L[ℝ] Space 4)

def initialCoord (a : Space 4) : Coeff 3 :=
  fun i => inner ℝ (startVector p L a) (firstAxes hc c p u h i.succ)

/-- 变分恒等式的右端，只用实际平行场及 Jacobi 初值解。 -/
def expected (q : M) (a : Space 4) (s : ℝ) : Space 4 :=
  (s * inner ℝ a (u:Space 4)) • alongChart I4 (fun s : ℝ => (A₀).F (s • (u:Space 4))) q ((J₀).vec 0) s +
    alongChart I4 (fun s : ℝ => (A₀).F (s • (u:Space 4))) q ((J₀).field (initialCoord hc c p u h L a)) s

/-- 仅在开弦上的微分识别，量词中的局部代表只须在最短域上相等。 -/
def RayLaw : Prop :=
  ∀ s ∈ Ioo 0 ℓ₀, ∀ q : M, (fun s : ℝ => (A₀).F (s • (u:Space 4))) s ∈ (extChartAt I4 q).source →
    ∀ B : Space 4 → Space 4, DifferentiableAt ℝ B (s • (u:Space 4)) →
      (extChartAt I4 q ∘ (A₀).F) =ᶠ[𝓝[(A₀).toFlow.D] (s • (u:Space 4))] B →
      ∀ a, fderiv ℝ B (s • (u:Space 4)) (s • a) = expected hc c p u h L q a s

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance basisAtZeroTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (L : Space 4 ≃L[ℝ] Space 4)

theorem coord_product {B : Space 4 → Space 4}
    (hs : Seed I4 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0)
    (hi : ∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b)
    (a b : Space 4) :
    inner ℝ a (u:Space 4) * inner ℝ b (u:Space 4) +
       initialCoord hc c p u h L a ⬝ᵥ initialCoord hc c p u h L b = inner ℝ a b := by
  have hv : ∀ a b, inner ℝ (startVector p L a) (startVector p L b) = inner ℝ a b := by
    intro a b
    rw [← metric_center I4 (p:M)]
    unfold startVector
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hi]
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]
    exact ((E₀).actual_hit hc c p h).2.1
  have h₁ := initial_chart (A:=A₀) (θ:=u) hs hd hl hz
  have hr : firstAxes hc c p u h 0 = startVector p L u := by
    apply (coframe I4 (p:M)).injective
    unfold firstAxes startVector
    rw [(J₀).tangent,ContinuousLinearEquiv.apply_symm_apply]
    exact (atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=0) (S:=Icc 0 ℓ₀) (at_origin hc c p u)).trans
      (h₁.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)))
  have he := resolution (Height.tangent_dim I4 (p:M)) (first_orth hc c p u h)
    (startVector p L a) (startVector p L b)
  rw [Fin.sum_univ_succ,hr,hv,hv,hv] at he
  exact he
end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance fieldInnerTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (L : Space 4 ≃L[ℝ] Space 4)

theorem model_inner {s : ℝ} (ht : s ∈ Icc 0 ℓ₀) (a b : Space 4) :
    let y := (fun s : ℝ => (A₀).F (s • (u:Space 4))) s
    metricIn I4 y (extChartAt I4 y y)
      (expected hc c p u h L y a s) (expected hc c p u h L y b s) =
    s^2 * (inner ℝ a (u:Space 4) * inner ℝ b (u:Space 4)) +
      ((J₀).v.J s *ᵥ initialCoord hc c p u h L a) ⬝ᵥ
      ((J₀).v.J s *ᵥ initialCoord hc c p u h L b) := by
  let d := J₀
  let y := (fun s : ℝ => (A₀).F (s • (u:Space 4))) s
  let V := fun a => d.field (initialCoord hc c p u h L a) s
  let W := fun a => (s * inner ℝ a (u:Space 4)) • d.vec 0 s + V a
  have he (a) : expected hc c p u h L y a s = coframe I4 y (W a) := by
    unfold W expected V
    rw [map_add,map_smul]
    have hev (X : ∀ r, TangentSpace I4 ((fun s : ℝ => (A₀).F (s • (u:Space 4))) r)) :
        coframe I4 y (X s) = alongChart I4 (fun s : ℝ => (A₀).F (s • (u:Space 4))) y X s :=
      atPoint_components (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=s) (y:=y) rfl X
    exact congrArg₂ (· + ·)
      (congrArg (fun z : Space 4 => (s * inner ℝ a (u:Space 4)) • z) (hev (d.vec 0)).symm)
      (hev (d.field (initialCoord hc c p u h L a))).symm
  have hv (a) : inner ℝ (V a) (d.vec 0 s) = 0 := d.normal ht _
  have hv' (a) : inner ℝ (d.vec 0 s) (V a) = 0 := (real_inner_comm _ _).trans (hv a)
  have hh : inner ℝ (d.vec 0 s) (d.vec 0 s) = 1 := by
    simpa using orthonormal_iff_ite.mp (d.ortho s ht) 0 0
  intro yy
  rw [he,he,metric_center]
  unfold W
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,hh,hv,hv']
  have hp : inner ℝ (V a) (V b) =
      (d.v.J s *ᵥ initialCoord hc c p u h L a) ⬝ᵥ (d.v.J s *ᵥ initialCoord hc c p u h L b) :=
    d.pairing ht _ _
  rw [hp]
  ring
end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 330000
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
local instance limitLinkTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (L : Space 4 ≃L[ℝ] Space 4)

theorem law_limit (hw : RayLaw hc c p u h L)
    {B : Space 4 → Space 4}
    (hcB : ContDiffAt ℝ 1 B (ℓ₀ • (u:Space 4)))
    (he : ∀ᶠ w in 𝓝[(A₀).toFlow.D] (ℓ₀ • (u:Space 4)),
      extChartAt I4 (X₀ u:M) ((A₀).F w) = B w) (a : Space 4) :
    fderiv ℝ B (ℓ₀ • (u:Space 4)) (ℓ₀ • a) = expected hc c p u h L (X₀ u:M) a ℓ₀ := by
  let d := J₀
  let q := (X₀ u:M)
  have ht := right_mem_Icc.mpr d.length.le
  have hp : (fun s : ℝ => (A₀).F (s • (u:Space 4))) ℓ₀ ∈ (extChartAt I4 q).source := by
    change (A₀).F (ℓ₀ • (u:Space 4)) ∈ _
    have ha : (A₀).F (ℓ₀ • (u:Space 4)) = q := at_exit hc c p u h
    rw [ha]
    exact mem_extChartAt_source _
  apply radial_limit (Y:=expected hc c p u h L q a) (G:=extChartAt I4 q ∘ (A₀).F) (D:=(A₀).toFlow.D) d.length hcB he
  · have hm : ContinuousWithinAt (fun s : ℝ => s * inner ℝ a (u:Space 4)) (Icc 0 ℓ₀) ℓ₀ :=
      continuousWithinAt_id.mul continuousWithinAt_const
    exact ((hm.smul
      (d.parallel 0 _ ht q hp).continuousWithinAt).add
        (((d.equation ht (initialCoord hc c p u h L a)).1 q hp).continuousWithinAt))
  · have hs := (d.unit.cont _ ht).mono (show Ioo 0 ℓ₀ ⊆ Icc 0 ℓ₀ from Ioo_subset_Icc_self)
    filter_upwards [self_mem_nhdsWithin,hs.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds' hp)] with s hs' hq
    exact fun hb he' => hw s hs' q hq B hb he' a
end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : P} {g : E → Form E} {c W : P → E}

/-- 在喷流的相空间里，位置和速度分别二阶光滑已足够。 -/
theorem jacobi_phase (h : MetricAt g (c z)) (hc : ContDiffAt ℝ 2 c z) (i j : P)
    (hv : ContDiffAt ℝ 2 W z) (heq : partialD j c =ᶠ[𝓝 z] W)
    (hgeo : ∀ᶠ y in 𝓝 z, nabla g c j W y = 0) :
    nabla g c j (nabla g c j (partialD i c)) z +
      curvatureForm (gamma g (c z)) (fderiv ℝ (gamma g) (c z))
        (partialD i c z) (W z) (W z) = 0 := by
  have he : nabla g c i W =ᶠ[𝓝 z] nabla g c j (partialD i c) := by
    filter_upwards [hc.continuousAt.eventually h.eventually,hc.eventually (by simp),
      eventually_eventually_nhds.mpr heq] with y hy ky ey
    have hy' : partialD j c =ᶠ[𝓝 y] W := ey
    exact (nabla_local hy'.symm g c i).trans (exchange hy ky i j)
  have hz : nabla g c i (fun _ => 0) z = 0 := by simp [nabla,partialD]
  have hk := nabla_commute h hc hv i j
  rw [nabla_local he g c j,nabla_local (V:=fun _ => 0) hgeo g c i,hz,heq.eq_of_nhds] at hk
  rw [← hk]
  abel

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}

theorem time_phase {w : (E × E) × ℝ} {f : (E × E) × ℝ → E} {u : E}
    (hf : ContDiffAt ℝ 2 f w)
    (hu : HasDerivAt (fun t => f (w.1,t)) u w.2) :
    partialD ((0:E × E),(1:ℝ)) f w = u := by
  have h : HasDerivAt (fun t : ℝ => (w.1,t)) ((0:E × E),(1:ℝ)) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' w.2)
  exact ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ h rfl).unique hu

variable [FiniteDimensional ℝ E]

/-- 在 C³ 度量下，局部测地线流对任意初始相向量的导数均满足 Jacobi 方程。 -/
theorem flow_jacobi (hg : MetricAt g x) (hd : ContDiffAt ℝ 3 g x) (v : E) :
    ∃ Φ : (E × E) × ℝ → E × E, ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),
      ContDiffAt ℝ 2 Φ w ∧ Runs g Φ w ∧
      let c := fun y => (Φ y).1
      let j := ((0:E × E),(1:ℝ))
      ∀ a : E × E, nabla g c j (nabla g c j (partialD (a,(0:ℝ)) c)) w +
        curvatureForm (gamma g (c w)) (fderiv ℝ (gamma g) (c w))
          (partialD (a,(0:ℝ)) c w) (Φ w).2 (Φ w).2 = 0 := by
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) hg.pos (by norm_num; exact hd) v
  let c := fun y => (Φ y).1
  let V := fun y => (Φ y).2
  let j := ((0:E × E),(1:ℝ))
  have he : c ((x,v),0) = x := congrArg Prod.fst hΦ.self_of_nhds.2.1
  have ht : Tendsto c (𝓝 ((x,v),(0:ℝ))) (𝓝 x) := by
    have h : ContinuousAt c ((x,v),0) := hΦ.self_of_nhds.1.fst.continuousAt
    simpa only [he] using h.tendsto
  have ha : ∀ᶠ y in 𝓝 ((x,v),(0:ℝ)), partialD j c y = V y ∧ nabla g c j V y = 0 := by
    filter_upwards [hΦ] with y hy
    have h₁ : partialD j c y = V y := time_phase hy.1.fst hy.2.2.1
    have h₂ : partialD j V y = -gamma g (c y) (V y) (V y) := time_phase hy.1.snd hy.2.2.2
    exact ⟨h₁,by rw [nabla,h₂,h₁,neg_add_cancel]⟩
  refine ⟨Φ,?_⟩
  filter_upwards [hΦ,ht.eventually hg.eventually,eventually_eventually_nhds.mpr ha] with w hw hm hs
  have hh : ∀ᶠ y in 𝓝 w, partialD j c y = V y ∧ nabla g c j V y = 0 := hs
  exact ⟨hw.1,hw.2, fun a => jacobi_phase (c:=c) (W:=V) hm hw.1.fst (a,0) j hw.1.snd
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)⟩
end BoundaryArea.LC
end
