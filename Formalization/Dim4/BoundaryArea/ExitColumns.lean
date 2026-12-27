import BoundaryArea.ProjectionBlock

/-! 正则出口的真实坐标微分、Gram 矩阵、两端速度和反向弦。 -/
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

theorem chart_speed_le (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : ℝ → X} (hx : a 0 = x) (ha : ContinuousAt a 0)
    {v : E} {w : F} (hv : HasDerivAt (P ∘ a) v 0) (hw : HasDerivAt (Q ∘ a) w 0) :
    ‖v‖ ≤ ‖w‖ := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have lim : Tendsto (fun r : ℝ => r * (r * ‖w‖)) (𝓝[>] 1) (𝓝 ‖w‖) := by
    simpa using hi.mul (hi.mul (tendsto_const_nhds (x:=‖w‖)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 1 < r := hr
  let k : ℝ≥0 := ⟨r,by linarith⟩
  obtain ⟨U,hU,hu⟩ := hp.2 k h
  obtain ⟨V,hV,hqv⟩ := hq.2 k h
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hv).norm
    ((hasDerivAt_iff_tendsto_slope.mp hw).norm.const_mul r |>.const_mul r)
  have hl : Tendsto a (𝓝[≠] 0) (𝓝 x) := hx ▸ ha.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hl.eventually (inter_mem hU hV)] with t ht
  have hi' : dist (P (a t)) (P (a 0)) ≤ r * (r * dist (Q (a t)) (Q (a 0))) :=
    (hu _ ht.1 _ (hx.symm ▸ mem_of_mem_nhds hU)).1.trans
      (mul_le_mul_of_nonneg_left (hqv _ ht.2 _ (hx.symm ▸ mem_of_mem_nhds hV)).2 k.2)
  rw [dist_eq_norm,dist_eq_norm] at hi'
  simp only [slope_def_module,norm_smul,Function.comp_apply]
  refine (mul_le_mul_of_nonneg_left hi' (norm_nonneg _)).trans_eq ?_
  ring

theorem chart_speed (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : ℝ → X} (hx : a 0 = x) (ha : ContinuousAt a 0)
    {v : E} {w : F} (hv : HasDerivAt (P ∘ a) v 0) (hw : HasDerivAt (Q ∘ a) w 0) :
    ‖v‖ = ‖w‖ := le_antisymm (chart_speed_le hp hq hx ha hv hw) (chart_speed_le hq hp hx ha hw hv)

theorem inner_of_equal_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] E} {B : V →L[ℝ] F} (h : ∀ a, ‖A a‖ = ‖B a‖) (a b) :
    inner ℝ (A a) (A b) = inner ℝ (B a) (B b) := by
  have e := congrArg (fun t : ℝ => t^2) (h (a+b))
  simp only [map_add,norm_add_sq_real,h] at e
  linarith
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

theorem radial_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a v : V) :
    HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a

theorem chart_inner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q x)
    {a : V → X} {z : V} (hx : a z = x) (ha : ContinuousAt a z)
    {A : V →L[ℝ] E} {B : V →L[ℝ] F}
    (hv : HasFDerivAt (P ∘ a) A z) (hw : HasFDerivAt (Q ∘ a) B z) (u v) :
    inner ℝ (A u) (A v) = inner ℝ (B u) (B v) := by
  apply inner_of_equal_norm
  intro y
  have ht : z = (fun t : ℝ => z + t • y) 0 := by simp
  exact chart_speed hp hq (a:=a ∘ (fun t : ℝ => z + t • y))
    (by simpa) (ha.comp_of_eq (radial_line z y).continuousAt ht.symm)
    (hv.comp_hasDerivAt_of_eq _ (radial_line z y) ht)
    (hw.comp_hasDerivAt_of_eq _ (radial_line z y) ht)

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
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
namespace ExitCoordinates
open MetricVolume
variable (e : ExitCoordinates M) (u : Dir)

def S : Space 3 →L[ℝ] Space 4 :=
  fderiv ℝ (fun a => ((e.src u).symm a : Space 4)) (e.src u u)

theorem S_deriv : HasFDerivAt (fun a => ((e.src u).symm a : Space 4)) (e.S u) (e.src u u) :=
  ((e.smooth u).differentiableAt le_rfl).hasFDerivAt

theorem S_inner (a b : Space 3) :
    inner ℝ (e.S u a) (e.S u b) = inner ℝ a b := by
  let P := e.src u
  have hs : OrthogonalChart (fun y : Dir => (y:Space 4)) u := by
    refine ⟨continuous_subtype_val.continuousAt, fun k hk => ⟨univ,univ_mem,?_⟩⟩
    intro x _ y _
    have h : 1 < (k:ℝ) := hk
    have hi : dist x y ≤ k * dist x y := le_mul_of_one_le_left dist_nonneg h.le
    exact ⟨hi,hi⟩
  have he : HasFDerivAt (P ∘ P.symm) (ContinuousLinearMap.id ℝ (Space 3)) (P u) := by
    apply (hasFDerivAt_id _).congr_of_eventuallyEq
    filter_upwards [P.open_target.mem_nhds (P.map_source (e.src_mem u))] with z hz
    exact P.right_inv hz
  exact chart_inner hs (e.source_orth u) (P.left_inv (e.src_mem u))
    (P.continuousAt_symm (P.map_source (e.src_mem u))) (e.S_deriv u) he a b

theorem S_normal (a : Space 3) : inner ℝ (e.S u a) (u:Space 4) = 0 := by
  let P := e.src u
  let y := fun t : ℝ => (P.symm (P u + t • a) : Space 4)
  have hy : HasDerivAt y (e.S u a) 0 :=
    (e.S_deriv u).comp_hasDerivAt_of_eq _ (radial_line (P u) a) (by simp [P])
  have hn (t) : inner ℝ (y t) (y t) = 1 := by
    have hu : ‖y t‖ = 1 := mem_sphere_zero_iff_norm.mp (P.symm (P u + t • a)).property
    rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have he : y 0 = (u:Space 4) := by
    simp only [y,zero_smul,add_zero,P.left_inv (e.src_mem u)]
  have hh := hy.inner ℝ hy
  simp only [hn,he] at hh
  have hd := hh.unique (hasDerivAt_const 0 (1:ℝ))
  rw [real_inner_comm (e.S u a)] at hd
  linarith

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

open Four
namespace ExitProjection

def axis (i : Fin 3) : Space 3 := PiLp.basisFun 2 ℝ (Fin 3) i

theorem axis_orth : Orthonormal ℝ axis := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [axis,PiLp.inner_apply,PiLp.basisFun_apply,eq_comm]

theorem axis_gram (L : Space 3 →L[ℝ] Space 3) (i j : Fin 3) :
    let D := LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 3))
        (PiLp.basisFun 2 ℝ (Fin 3)) L.toLinearMap
    inner ℝ (L (axis i)) (L (axis j)) = (Dᵀ * D) i j := by
  intro D
  rw [PiLp.inner_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm,RCLike.inner_apply]
  simp [D,axis,LinearMap.toMatrix_apply]

end ExitProjection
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
open Submodule

def terminalBasis (x : (I4).boundary M) : Fin 4 → TangentSpace I4 (x:M) :=
  Fin.cons (height4.normal (x:M)) (fun i => (height4.basis x i).val)

theorem terminal_orth (x : (I4).boundary M) : Orthonormal ℝ (terminalBasis x) := by
  let b := height4.basis x
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold terminalBasis
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [real_inner_self_eq_norm_sq,height4.unit]
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero j),if_false]
    exact mem_orthogonal_singleton_iff_inner_right.mp (b j).property
  · rename_i i
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_false]
    exact mem_orthogonal_singleton_iff_inner_left.mp (b i).property
  · rename_i i j
    simp only [Fin.cons_succ,Fin.succ_inj]
    exact orthonormal_iff_ite.mp b.orthonormal i j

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

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

local instance wallModelTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

namespace ExitCoordinates
open MetricVolume
variable (hc : (height4.boundaryForm M).lower 1) (c : Dir)

def rawChart (x y : (I4).boundary M) := extChartAt I4 (x:M) (y:M)

variable [CompactSpace M]
include hc c in
theorem model_orth (x : (I4).boundary M) :
    ∃ L : Space 4 ≃L[ℝ] Space 4,
      OrthogonalChart (L ∘ rawChart x) x ∧
        ∀ u v, inner ℝ ((coframe I4 (x:M)).symm u) ((coframe I4 (x:M)).symm v) =
          inner ℝ (L u) (L v) := by
  let φ := extChartAt I4 (x:M)
  let A := (coframe I4 (x:M)).symm
  obtain ⟨L,_,_,hL,_,_⟩ := target_plane x c
  have hn (v : Space 4) : ‖A v‖ = ‖L.symm v‖ := by
    have hg := hL (L.symm v)
    rw [L.apply_symm_apply] at hg
    have hh := metric_center I4 (x:M) (A v) (A v)
    simp only [A,ContinuousLinearEquiv.apply_symm_apply,real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hh.symm.trans hg)
  refine ⟨L.symm,?_,?_⟩
  · refine ⟨L.symm.continuous.continuousAt.comp ((continuousAt_extChartAt (I:=I4) (x:M)).comp
      continuous_subtype_val.continuousAt),?_⟩
    intro K hK
    have hk : 1 < (K:ℝ) := by exact_mod_cast hK
    obtain ⟨U,hU,_,h⟩ := chart_between (wall_short hc) (x:M) L hL hk
    refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,?_⟩
    intro a ha b hb
    exact h _ ha _ hb
  · intro u v
    have he := congrArg (fun t : ℝ => t^2) (hn (u+v))
    simp only [map_add,norm_add_sq_real,hn] at he
    change inner ℝ (A u) (A v) = _
    linarith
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

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance exitMapTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 方向图中的真实出口映射。 -/
def hitMap := X₀ ∘ ((E₀).src u).symm

theorem map_deriv (h : u ∈ regularDirs D₀ p) :
    let e := E₀
    let X := hitMap hc c p u
    let a := e.src u u
    X a = X₀ u ∧ ContinuousAt X a ∧
      HasFDerivAt (e.dst (X₀ u) ∘ X) (e.linear hc c p u) a := by
  let e := E₀
  let P := e.src u
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := h
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]
    exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (A₀).toFlow v (X₀ v) := fun _ hv => e.actual_hit hc c p hv
  have hN := hR.mem_nhds hU
  have hX : ContinuousAt X₀ u :=
    ((polarAt_full hc c p).hit_continuous hc hE).continuousAt hN
  have h₀ : u ∈ interior (hitSet hc c p) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hN] with v hv
    have hh := hE v hv
    change Hits (A₀).toFlow v (endpoint hc c p v)
    rwa [← e.agrees hc c p hv]
  have hs := P.left_inv (e.src_mem u)
  have ht := P.continuousAt_symm (P.map_source (e.src_mem u))
  refine ⟨congrArg X₀ hs,hX.comp_of_eq ht hs,?_⟩
  apply ((e.expr_smooth hc c p h₀).differentiableAt le_rfl).hasFDerivAt.congr_of_eventuallyEq
  have hn : P.symm ⁻¹' R ∈ 𝓝 (P u) := ht.preimage_mem_nhds (by rwa [hs])
  filter_upwards [hn] with z hz
  change e.dst (X₀ u) (X₀ (P.symm z)) =
    e.dst (endpoint hc c p u) (endpoint hc c p (P.symm z))
  rw [show X₀ u = _ from e.agrees hc c p h,show X₀ (P.symm z) = _ from e.agrees hc c p hz]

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

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance exitGermTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def Zraw := fderiv ℝ (rawChart (X₀ u) ∘ hitMap hc c p u) ((E₀).src u u)

/-- 时间函数、终点附近的极坐标延拓、真实出口导数的表达。 -/
theorem end_germ (h : u ∈ regularDirs D₀ p) :
    let x := X₀ u
    let L := 2*half (p,x)
    let z := L • (u:Space 4)
    let e := E₀
    ∃ (B : Space 4 → Space 4) (τ : Space 4 → ℝ),
      ContDiffAt ℝ 1 B z ∧
      (∀ᶠ w in 𝓝[(A₀).toFlow.D] z, extChartAt I4 (x:M) ((A₀).F w) = B w) ∧
      τ (u:Space 4) = L ∧ ContDiffAt ℝ 1 τ (u:Space 4) ∧
      (∀ᶠ v : Dir in 𝓝 u, τ (v:Space 4) = dist (p:M) (X₀ v:M) ∧
        Hits (A₀).toFlow v (X₀ v)) ∧
      HasFDerivAt (rawChart x ∘ hitMap hc c p u) (Zraw hc c p u) (e.src u u) ∧
      ∀ a : Space 3,
        let y := e.S u a
        Zraw hc c p u a =
          fderiv ℝ B z (L • y + (fderiv ℝ τ (u:Space 4) y) • (u:Space 4)) ∧
        height4.h (Zraw hc c p u a) = 0 := by
  let x := X₀ u
  let e := E₀
  let P := e.src u
  let W := fun a => (P.symm a : Space 4)
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := h
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]; exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (A₀).toFlow v (X₀ v) := fun _ hv => e.actual_hit hc c p hv
  obtain ⟨B,τ,q,hB,hb,ht,_,hd,hq,_,hdq,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hE hU
  have hs := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 4) := congrArg Subtype.val hs
  have hp : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have H := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hs] at H
  rw [nhdsWithin_eq_nhds.mpr (hR.mem_nhds hU)] at he
  have hcq : HasFDerivAt q (fderiv ℝ q (u:Space 4)) (W (P u)) := by
    rw [hw]; exact (hq.differentiableAt le_rfl).hasFDerivAt
  have hg := hcq.comp _ (e.S_deriv u)
  have hh : rawChart x ∘ hitMap hc c p u =ᶠ[𝓝 (P u)] q ∘ W := by
    filter_upwards [hp.eventually he] with a ha
    exact ha.2.2.symm
  have hz := hg.congr_of_eventuallyEq hh
  have hz' : Zraw hc c p u = (fderiv ℝ q (u:Space 4)).comp (e.S u) := hz.fderiv
  dsimp only
  rw [Shot.length_eq]
  refine ⟨B,τ,hB,hb,ht,hd,?_,hz.differentiableAt.hasFDerivAt,?_⟩
  · filter_upwards [he,hR.mem_nhds hU] with v hv hv'
    exact ⟨hv.1,hE v hv'⟩
  intro a
  rw [hz']
  exact (hdq.2 (e.S u a)).2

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

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance endGramTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def Zcol (i : Fin 3) : TangentSpace I4 (X₀ u:M) :=
  (coframe I4 (X₀ u:M)).symm (Zraw hc c p u (axis i))

theorem Z_gram (h : u ∈ regularDirs D₀ p) (i j : Fin 3) :
    inner ℝ (Zcol hc c p u i) (Zcol hc c p u j) =
      ((D₀ p u)ᵀ * (D₀ p u)) i j := by
  let e := E₀
  obtain ⟨he,ht,hd⟩ := map_deriv hc c p u h
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := end_germ hc c p u h
  obtain ⟨L,hL,hl⟩ := model_orth hc c (X₀ u)
  have hg := chart_inner hL (e.target_orth (X₀ u))
      he ht (L.hasFDerivAt.comp _ hz) hd (axis i) (axis j)
  unfold Zcol
  rw [hl]
  refine hg.trans ?_
  have hu : u ∈ e.regularSet hc c p := by rw [← e.directions hc c p]; exact h
  have hm : D₀ p u = LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 3))
      (PiLp.basisFun 2 ℝ (Fin 3)) (e.linear hc c p u).toLinearMap := by
    change e.matrixAt hc c p u = _
    rw [matrixAt,if_pos hu]
  rw [hm]
  exact axis_gram _ i j

theorem Z_wall (h : u ∈ regularDirs D₀ p) (j : Fin 3) :
    inner ℝ (Zcol hc c p u j) (terminalBasis (X₀ u) 0) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hz⟩ := end_germ hc c p u h
  unfold Zcol terminalBasis
  rw [Fin.cons_zero,real_inner_comm,height4.normal_inner,ContinuousLinearEquiv.apply_symm_apply,(hz _).2,mul_zero,neg_zero]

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

    [IsRiemannianManifold I4 M]

variable [CompactSpace M]
local instance volumeEndTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def exitColumns : Mat 3 := columns (terminalBasis (X₀ u)) (Zcol hc c p u)

/-- 右乘任一起点正交换基的转置都不改变出口密度。 -/
theorem exit_det (h : u ∈ regularDirs D₀ p) {W : Mat 3} (hw : Wᵀ * W = 1) :
    |(exitColumns hc c p u * Wᵀ).det| = |(D₀ p u).det| :=
  oriented (Height.tangent_dim I4 (X₀ u:M)) (terminal_orth _) (Z_wall hc c p u h)
    (Z_gram hc c p u h) hw

theorem exitColumns_gram (h : u ∈ regularDirs D₀ p) :
    (exitColumns hc c p u)ᵀ * exitColumns hc c p u = (D₀ p u)ᵀ * (D₀ p u) := by
  ext i j
  exact (gram (Height.tangent_dim I4 (X₀ u:M)) (terminal_orth _)
    (Z_wall hc c p u h) i j).trans (Z_gram hc c p u h i j)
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

namespace ExitCoordinates
variable {x y : M}

/-- 仅按端点相等改写纤维的基点，不涉及沿曲线平移。 -/
def atPoint (h : x = y) (v : TangentSpace I4 x) : TangentSpace I4 y :=
  h ▸ v

omit [IsManifold I4 3 M] in
theorem atPoint_inner (h : x = y) (v w : TangentSpace I4 x) :
    inner ℝ (atPoint h v) (atPoint h w) = inner ℝ v w := by
  subst y
  rfl

omit [IsManifold I4 3 M] in
theorem atPoint_orth (h : x = y) {b : Fin 4 → TangentSpace I4 x}
    (ho : Orthonormal ℝ b) : Orthonormal ℝ (fun i => atPoint h (b i)) := by
  subst y
  exact ho

omit [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem atPoint_velocity {γ : ℝ → M} {S : Set ℝ} {t : ℝ} (h : γ t = y) :
    coframe I4 y (atPoint h (curveVelocity I4 γ S t)) =
      derivWithin (extChartAt I4 y ∘ γ) S t := by
  subst y
  exact (coframe I4 (γ t)).apply_symm_apply _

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

    [IsRiemannianManifold I4 M]

variable {p x : (I4).boundary M} {c θ : Dir} {A : Polar (Space 4) p}
namespace ExitCoordinates

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
theorem initial_chart {B : Space 4 → Space 4} {L : Space 4 ≃L[ℝ] Space 4}
    (hs : Seed I4 A.toFlow B) (hd : HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0)
    {l : ℝ} (hl : 0 < l) (hz : l • (θ:Space 4) ∈ A.toFlow.D) :
    HasDerivWithinAt (fun t : ℝ => extChartAt I4 (p:M) (A.F (t • (θ:Space 4))))
      (L θ) (Icc 0 l) 0 := by
  let f := fun t : ℝ => t • (θ:Space 4)
  have hv : HasDerivAt f (θ:Space 4) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (θ:Space 4)
  have hf : MapsTo f (Icc 0 l) A.toFlow.D := by
    intro t ht
    have hh := A.toFlow.star_D hz (show t/l ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh
  have h₀ : f 0 = 0 := zero_smul ℝ _
  have ht : Tendsto f (𝓝[Icc 0 l] 0) (𝓝[A.toFlow.D] 0) := by
    rw [← h₀]
    exact hv.continuousAt.continuousWithinAt.tendsto_nhdsWithin hf
  have he : (fun t : ℝ => extChartAt I4 (p:M) (A.F (t • (θ:Space 4)))) =ᶠ[𝓝[Icc 0 l] 0] B ∘ f :=
    (ht.eventually hs.2).mono fun _ h => h.2.1
  exact (hd.comp_hasDerivAt_of_eq 0 hv h₀.symm).hasDerivWithinAt.congr_of_eventuallyEq
    he (he.eq_of_nhdsWithin (left_mem_Icc.mpr hl.le))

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem backwards_derivative {f g : ℝ → E} {v : E} (hl : 0 < L)
    (h : HasDerivWithinAt f v (Icc 0 L) 0) (he : ∀ t ∈ Icc 0 L, g t = f (L-t)) :
    derivWithin g (Icc 0 L) L = -v := by
  let b := fun t : ℝ => L-t
  have hb : HasDerivAt b (-1) L := (hasDerivAt_id' L).const_sub L
  have hm : MapsTo b (Icc 0 L) (Icc 0 L) :=
    fun t ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hf : HasDerivWithinAt f v (Icc 0 L) (b L) := by simpa only [b,sub_self] using h
  have hd : HasDerivWithinAt (f ∘ b) (-v) (Icc 0 L) L := by
    simpa only [neg_one_smul] using hf.scomp L hb.hasDerivWithinAt hm
  have ht := right_mem_Icc.mpr hl.le
  exact (hd.congr_of_mem he ht).derivWithin (uniqueDiffOn_Icc hl L ht)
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

variable [CompactSpace M]
local instance reverseRealTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem incoming_hits {x : (I4).boundary M} (hne : x ≠ p) :
    Hits (A₀).toFlow (incoming hc c D₀ p x) x := by
  unfold incoming
  split
  · rename_i h
    have he : X₀ h.choose = x := h.choose_spec.2
    have ht : Hits (A₀).toFlow h.choose (X₀ h.choose) :=
      (naturalCoordinates hc c).actual_hit hc c p h.choose_spec.1
    rw [he] at ht
    exact ht
  change Hits (A₀).toFlow (arrival_exists hc c p x hne).choose x
  have hh := (arrival_exists hc c p x hne).choose_spec.2
  unfold exitPoint at hh
  split at hh
  · rename_i h
    have ht := h.choose_spec
    rw [hh] at ht
    exact ht
  exact (hne hh.symm).elim

theorem reversed_path (h : u ∈ regularDirs D₀ p) :
    let x := X₀ u
    let l := 2 * half (p,x)
    let v := incoming hc c D₀ x p
    let Q := polarAt hc c x
    Hits Q.toFlow v p ∧
      ∀ t ∈ Icc 0 l, (A₀).F (t • (u:Space 4)) = Q.F ((l-t) • (v:Space 4)) := by
  let x := X₀ u
  let l := dist (p:M) (x:M)
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  have hu : Hits (A₀).toFlow u x := (E₀).actual_hit hc c p h
  have hne : p ≠ x := fun he => (dist_pos.mp hu.1) (congrArg Subtype.val he)
  have hv : Hits Q.toFlow v p := incoming_hits hc c x hne
  have he : dist (x:M) (p:M) = l := dist_comm _ _
  have hseg := hv.unit
  rw [he] at hseg
  let β := fun s : ℝ => Q.F ((l-s) • (v:Space 4))
  have hb : UnitSegment β l := hseg.backwards le_rfl le_rfl
  have h₀ : β 0 = (p:M) := by
    have hm := hv.2.2
    rw [he] at hm
    simpa only [β,sub_zero] using hm
  have h₁ : β l = (x:M) := by simp only [β,sub_self,zero_smul,Q.origin]
  obtain ⟨_,_,_,k,_⟩ := (polarAt_full hc c p).localDisk
  obtain ⟨w,_,hw,hw'⟩ := k.realizes hu.1 β hb h₀
  have hh : Hits (A₀).toFlow w x := ⟨hu.1,by rw [k.shortest]; exact hw,
    (hw' l (right_mem_Icc.mpr hu.1.le)).trans h₁⟩
  have hs := (first_direction_spec hc c p (x:=x) ⟨u,h,rfl⟩).2
  have heq : w = u := ((hs w).mp hh).trans ((hs u).mp hu).symm
  subst w
  dsimp only
  rw [Shot.length_eq]
  exact ⟨hv,hw'⟩
end ExitCoordinates
end BoundaryArea.Four
end
