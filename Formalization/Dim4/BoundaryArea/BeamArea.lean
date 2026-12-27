import BoundaryArea.RayProjection

/-! 真实出口的投影和体积因子，从开弦上的变分公式导出终点矩阵及平坦拉回，再接入四维面积比较。 -/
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
local instance jacobiColumnsTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 出口第 j 列分解为固定时间 Jacobi 场与变出口时间产生的速度项。 -/
theorem exit_column (hw : RayLaw hc c p u h L) (j : Fin 3) :
    ∃ r : ℝ, Zcol hc c p u j =
      atPoint (at_exit hc c p u h)
        ((J₀).field (initialCoord hc c p u h L ((E₀).S u (axis j))) ℓ₀) +
        r • finalAxes hc c p u h 0 := by
  let d := J₀
  let q := (X₀ u:M)
  let a := (E₀).S u (axis j)
  obtain ⟨B,τ,hb,he,_,_,_,_,hz⟩ := end_germ hc c p u h
  have hD : ∀ t ∈ Icc 0 ℓ₀, t • (u:Space 4) ∈ (A₀).toFlow.D := by
    have h₀ : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
      rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
    intro t ht
    have hh := (A₀).toFlow.star_D h₀ (show t/ℓ₀ ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg ht.1 d.length.le,(div_le_one d.length).mpr ht.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ d.length.ne'] at hh
  have hr : coframe I4 q (finalAxes hc c p u h 0) = fderiv ℝ B (ℓ₀ • (u:Space 4)) (u:Space 4) := by
    unfold finalAxes
    rw [(J₀).tangent,atPoint_velocity (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=ℓ₀) (S:=Icc 0 ℓ₀) (at_exit hc c p u h)]
    exact last_radial (G:=extChartAt I4 q ∘ (A₀).F) d.length hD hb he
  have hJ := law_limit hc c p u h L hw hb he a
  have hno : inner ℝ a (u:Space 4) = 0 := (E₀).S_normal u _
  rw [expected,hno,mul_zero,zero_smul,zero_add] at hJ
  refine ⟨fderiv ℝ τ (u:Space 4) a,?_⟩
  let r := fderiv ℝ τ (u:Space 4) a
  let H := fderiv ℝ B (ℓ₀ • (u:Space 4))
  have hz' : coframe I4 q (Zcol hc c p u j) = H (ℓ₀ • a + r • (u:Space 4)) :=
    ((coframe I4 q).apply_symm_apply (Zraw hc c p u (axis j))).trans (hz (axis j)).1
  apply (coframe I4 q).injective
  rw [hz', map_add H, map_smul H r, map_add (coframe I4 q), map_smul (coframe I4 q),hr]
  apply congrArg (fun y => y + r • H (u:Space 4))
  exact hJ.trans (atPoint_components (γ:=(fun s : ℝ => (A₀).F (s • (u:Space 4)))) (t:=ℓ₀) (at_exit hc c p u h)
    (d.field (initialCoord hc c p u h L a))).symm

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
local instance columnRealTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem column_inner (hw : RayLaw hc c p u h L) (i j : Fin 3) :
    inner ℝ (Zcol hc c p u j) (finalAxes hc c p u h i.succ) =
      ((J₀).v.J ℓ₀ * rotation hc c p u h L) i j := by
  obtain ⟨r,hr⟩ := exit_column hc c p u h L hw j
  rw [hr,inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp (final_orth hc c p u h),
    if_neg (Fin.succ_ne_zero i).symm,mul_zero,add_zero]
  unfold finalAxes
  rw [atPoint_inner]
  exact (J₀).coord (right_mem_Icc.mpr (J₀).length.le)
    ((J₀).v.J ℓ₀ *ᵥ initialCoord hc c p u h L ((E₀).S u (axis j))) i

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

theorem interior_radius {D : Set (Space 4)} {u : Dir} {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ v : Dir in 𝓝 u, ∀ r ∈ Icc 0 L, r • (v:Space 4) ∈ D) (hl : s < L) :
    D ∈ 𝓝 (s • (u:Space 4)) := by
  rw [nhds_subtype _ u] at h
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp h
  let z := s • (u:Space 4)
  have hz : ‖z‖ = s := by
    unfold z
    rw [norm_smul,Angle.unit,Real.norm_eq_abs,abs_of_pos hs,mul_one]
  have hp : 0 < ‖z‖ := hz.symm ▸ hs
  have hc : ContinuousAt (fun w : Space 4 => ‖w‖⁻¹ • w) z :=
    (continuousAt_id.norm.inv₀ hp.ne').smul continuousAt_id
  have he : ‖z‖⁻¹ • z = (u:Space 4) := by
    rw [hz]
    exact inv_smul_smul₀ hs.ne' _
  have hv : ∀ᶠ w in 𝓝 z, ‖w‖⁻¹ • w ∈ V := hc.preimage_mem_nhds (by rwa [he])
  have hn : ∀ᶠ w in 𝓝 z, ‖w‖ ∈ Ioo 0 L :=
    continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hp (by rwa [hz]))
  filter_upwards [hv,hn] with w hw ht
  let v : Dir := ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),inv_mul_cancel₀ ht.1.ne'])⟩
  have hm : ∀ r ∈ Icc 0 L, r • (v:Space 4) ∈ D := @hsub v hw
  have hh : ‖w‖ • ‖w‖⁻¹ • w ∈ D := hm _ (Ioo_subset_Icc_self ht)
  rwa [smul_inv_smul₀ ht.1.ne'] at hh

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
local instance flatFromJacTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

theorem open_pull (hw : RayLaw hc c p u h L) {B : Space 4 → Space 4}
    (hs : Seed I4 (A₀).toFlow B) (hd : HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0)
    (hi : ∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) :
    OpenJacobi (A₀) u (J₀).v (initialCoord hc c p u h L) := by
  intro s ht a b
  let z := s • (u:Space 4)
  let y := (A₀).F z
  let H := extChartAt I4 y ∘ (A₀).F
  have hz : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  obtain ⟨hm,hy⟩ := beam_inside (A:=A₀) (θ:=u) (wall_short hc) (J₀).length hz ht
  have hh : DifferentiableAt ℝ H z := ((polarAt_full hc c p).center hm hy).1.hasFDerivAt.differentiableAt
  have hh' := hw s ht y (mem_extChartAt_source _) H hh Filter.EventuallyEq.rfl
  have hp := model_inner hc c p u h L (Ioo_subset_Icc_self ht) a b
  dsimp only at hp
  rw [← hh' a,← hh' b] at hp
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at hp
  have ha := coord_product hc c p u h L hs hd hi a b
  change s * (s * centerPull I4 (A₀).F z a b) = _ at hp
  rw [← ha]
  change s^2 * (centerPull I4 (A₀).F z a b - _ + _) = _
  linarith only [hp]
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
local instance openShortestTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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
theorem domain_open {s : ℝ} (ht : s ∈ Ioo 0 ℓ₀) :
    (A₀).toFlow.D ∈ 𝓝 (s • (u:Space 4)) := by
  obtain ⟨B,τ,_,_,hτ,hd,he,_⟩ := end_germ hc c p u h
  obtain ⟨r,hs,hr⟩ := exists_between ht.2
  have hc' : ContinuousAt (fun v : Dir => τ (v:Space 4)) u :=
    hd.continuousAt.comp continuous_subtype_val.continuousAt
  have h₁ : ∀ᶠ v : Dir in 𝓝 u, r < τ (v:Space 4) :=
    hc'.preimage_mem_nhds (Ioi_mem_nhds (by rwa [hτ]))
  apply interior_radius ht.1 _ hs
  filter_upwards [he,h₁] with v hv hv'
  rw [hv.1] at hv'
  intro y hy
  let d := dist (p:M) (X₀ v:M)
  have hm := (A₀).toFlow.star_D hv.2.2.1 (show y/d ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hy.1 hv.2.1.le,(div_le_one hv.2.1).mpr (hy.2.trans hv'.le)⟩)
  change (y/d) • d • (v:Space 4) ∈ (A₀).toFlow.D at hm
  rwa [smul_smul,div_mul_cancel₀ _ hv.2.1.ne'] at hm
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
local instance rayLawTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (o : WithOrigin c (polarAt hc c p))

/-- 对实际极坐标的初值导数验证开弦变分公式。 -/
def InteriorLaw : Prop :=
  ∀ (B : Space 4 → Space 4) (L : Space 4 ≃L[ℝ] Space 4),
    Seed I4 (A₀).toFlow B → HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0 →
    (∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) →
    RayLaw hc c p u h L

def sourceMatrix : Mat 3 :=
  rotation hc c p u h (Classical.choose (Classical.choose_spec o))

theorem sourceMatrix_orth : (sourceMatrix hc c p u h o)ᵀ * sourceMatrix hc c p u h o = 1 := by
  let ho := Classical.choose_spec (Classical.choose_spec o)
  exact rotation_orth hc c p u h ho.1 ho.2.1 ho.2.2.1

def projectedD : Mat 3 := exitColumns hc c p u * (sourceMatrix hc c p u h o)ᵀ

theorem projected_volume :
    |(projectedD hc c p u h o).det| = |(D₀ p u).det| :=
  exit_det hc c p u h (sourceMatrix_orth hc c p u h o)

/-- 反向定义的余弦等于分块的左上角。 -/
theorem terminal_angle (ox : WithOrigin c (polarAt hc c (X₀ u))) :
    inner ℝ (finalAxes hc c p u h 0) (terminalBasis (X₀ u) 0) = b₀ (p,X₀ u) :=
  final_cosine hc c p u h ox

end ExitCoordinates
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M} {F : Flow E p}

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]
local instance differentialStageTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

/-- 本地相空间导数以真实射线为自变量，速度分量也包含在内。 -/
theorem Seed.phase_smooth {B : E → E} (h : Seed I F B)
    (hs : ShortCharts (I.interior M)) (hz : z ∈ F.D) (hn : z ≠ 0)
    (ht : t ∈ Ioo (0:ℝ) 1) (hta : t < a) (ha : F.D ∈ 𝓝 (a • z))
    (hq : beam F z t ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 1 (fun w => recordAt I q (beam F w) t) z := by
  have hb := beam_arc (F:=F) hs (ht.1.trans hta) hta ht.1 (mem_of_mem_nhds ha) hn
  obtain ⟨p,hp⟩ := h.launch hs hz hn t ht
  obtain ⟨P,hP,_,_,hh⟩ := (hp.switch hb hq).obtain_data hb
  apply hP.congr_of_eventuallyEq
  have hc : ContinuousAt (fun w : E => a • w) z := continuousAt_const.smul continuousAt_id
  filter_upwards [hh,hc.preimage_mem_nhds ha,eventually_ne_nhds hn] with w hw hw' hn'
  obtain ⟨γ,hγ,_,he⟩ := hw
  have hw'' : a • w ∈ F.D := hw'
  exact ((beam_arc hs (ht.1.trans hta) hta ht.1 hw'' hn').same_record hγ q).trans he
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
local instance recordSmoothTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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
theorem beam_record {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {q : M}
    (hq : beam (A₀).toFlow (ℓ₀ • (u:Space 4)) t ∈ (extChartAt I4 q).source)
    (o : WithOrigin c (A₀)) :
    ContDiffAt ℝ 1 (fun w => recordAt I4 q (beam (A₀).toFlow w) t)
      (ℓ₀ • (u:Space 4)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  have hl := (J₀).length
  have hz : ℓ₀ • (u:Space 4) ∈ (A₀).toFlow.D := by
    rw [Shot.length_eq]; exact ((E₀).actual_hit hc c p h).2.1
  have hn : ℓ₀ • (u:Space 4) ≠ 0 := smul_ne_zero hl.ne'
    (norm_pos_iff.mp (by rw [Angle.unit]; norm_num))
  have ha : (A₀).toFlow.D ∈ 𝓝 (r • ℓ₀ • (u:Space 4)) := by
    rw [smul_smul]
    exact domain_open hc c p u h ⟨mul_pos (ht.1.trans hr) hl,
      mul_lt_of_lt_one_left hl hr'⟩
  obtain ⟨B,_,hB,_⟩ := o
  exact hB.phase_smooth (wall_short hc) hz hn ht hr ha hq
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
local instance actualLawTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def BeamLaw : Prop :=
  ∀ (B : Space 4 → Space 4) (L : Space 4 ≃L[ℝ] Space 4),
    Seed I4 (A₀).toFlow B → HasFDerivAt B (L : Space 4 →L[ℝ] Space 4) 0 →
    (∀ a b, metricIn I4 (p:M) (extChartAt I4 (p:M) (p:M)) (L a) (L b) = inner ℝ a b) →
    ∀ s ∈ Ioo 0 ℓ₀, ∀ q : M, (A₀).F (s • (u:Space 4)) ∈ (extChartAt I4 q).source →
      ∀ a, fderiv ℝ (extChartAt I4 q ∘ (A₀).F) (s • (u:Space 4)) (s • a) =
        expected hc c p u h L q a s

theorem of_beam (H : BeamLaw hc c p u h) : InteriorLaw hc c p u h := by
  intro B L hb hd hi s ht q hq G _ he a
  rw [nhdsWithin_eq_nhds.mpr (domain_open hc c p u h ht)] at he
  rw [← he.fderiv_eq]
  exact H B L hb hd hi s ht q hq a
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
local instance linkOnlyTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

variable (o : WithOrigin c (polarAt hc c p))
def link (ox : WithOrigin c (polarAt hc c (X₀ u))) (H : InteriorLaw hc c p u h) : EndpointLink hc c p u h where
  D := projectedD hc c p u h o
  volume := projected_volume hc c p u h o
  e := by
    let ho := Classical.choose_spec (Classical.choose_spec o)
    have h₁ := H _ _ ho.1 ho.2.1 ho.2.2.1
    exact assemble (Height.tangent_dim I4 (X₀ u:M))
      (final_orth hc c p u h) (terminal_orth _) (terminal_angle hc c p u h ox)
      (Z_wall hc c p u h) (sourceMatrix_orth hc c p u h o) (column_inner hc c p u h _ h₁)

theorem TD (ox : WithOrigin c (polarAt hc c (X₀ u))) (H : InteriorLaw hc c p u h) :
    transverse (finalAxes hc c p u h) (terminalBasis (X₀ u)) * projectedD hc c p u h o =
      (J₀).v.J ℓ₀ :=
  (link hc c p u h o ox H).e.endMap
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
local instance flatReduceTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

def InteriorLaws := ∀ v, ∀ h : v ∈ regularDirs D₀ p, InteriorLaw hc c p v h

theorem recovers_flat (H : InteriorLaws hc c p) (o : WithOrigin c (A₀)) :
    FlatPull hc c p := by
  intro v h hk s hs a b
  let d := radialSolution hc c p v h
  obtain ⟨B,L,hB,hd,hi,_⟩ := o
  have hj := open_pull hc c p v h L (H v h B L hB hd hi) hB hd hi s hs a b
  have hz := jacobi_of_zero d.v d.length (fun t ht => (congrFun d.curvature t).trans (hk t ht)) hs
  rw [hz,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hj
  apply mul_left_cancel₀ (show s^2 ≠ 0 by exact (pow_pos hs.1 2).ne')
  linarith only [hj]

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
local instance beamApplyTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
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

/-- 原坐标图的行列式绝对值。 -/
theorem true_volume :
    |(projectedD hc c p u h (polarAt_origin hc c p)).det| = |(D₀ p u).det| :=
  projected_volume hc c p u h (polarAt_origin hc c p)

theorem true_projection (H : BeamLaw hc c p u h) :
    transverse (finalAxes hc c p u h) (terminalBasis (X₀ u)) * projectedD hc c p u h (polarAt_origin hc c p) =
      (J₀).v.J ℓ₀ :=
  TD hc c p u h (polarAt_origin hc c p) (polarAt_origin hc c (X₀ u)) (of_beam hc c p u h H)

def actualLinks (H : ∀ v, ∀ hv : v ∈ regularDirs D₀ p, BeamLaw hc c p v hv)
    (v : Dir) (hv : v ∈ regularDirs D₀ p) : EndpointLink hc c p v hv :=
  link hc c p v hv (polarAt_origin hc c p) (polarAt_origin hc c (X₀ v)) (of_beam hc c p v hv (H v hv))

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
local instance beamAreaTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p

open ExitCoordinates
variable [MeasurableSpace M] [BorelSpace M]

theorem area_from_beam4 [Nonempty ((I4).boundary M)] (hr : RicciSign I4 M)
    (H : ∀ q v, ∀ hv : v ∈ regularDirs D₀ q, BeamLaw hc c q v hv)
    (a : ∀ q, ∃ K > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Nonempty (Weak.Family q K δ (exitDivergence hc c q (actualLinks hc c q (H q))))) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  area_from_index4 hc c hr (fun q => actualLinks hc c q (H q))
    (fun q => recovers_flat hc c q (fun v hv => of_beam hc c q v hv (H q v hv)) (polarAt_origin hc c q))
    (fun q hq => ⟨hq,a q⟩)

theorem area_bound_from_beam4 (hr : RicciSign I4 M)
    (H : ∀ v, ∀ hv : v ∈ regularDirs D₀ p, BeamLaw hc c p v hv)
    (a : ∃ K > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Nonempty (Weak.Family p K δ (exitDivergence hc c p (actualLinks hc c p H)))) :
    (μH[(3:ℝ)] ((I4).boundary M)).toReal ≤
      (μH[(3:ℝ)] (sphere (0:Space 4) 1)).toReal :=
  area_bound_from_index4 hc c p hr (actualLinks hc c p H)
    ⟨⟨(naturalCoordinates hc c).dst p,(naturalCoordinates hc c).target_orth p⟩,a⟩
end BoundaryArea.Four
end
