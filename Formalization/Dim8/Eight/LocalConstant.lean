import Eight.Translate
import Eight.SmallEnergy

/-! 将方向能量和逼近误差转为欧氏坐标的平方积分，推出开凸坐标片内正交补元素几乎处处为常数。 -/
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace BoundaryArea.Flat
open LC Intrinsic Neumann Eight.Body
local notation "E" => Space 8
local notation "J" => Fin 8

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : ℝ} {F G : X → E}
  {W : J → E} {L : ℝ} {y u : X → ℝ} {s : ℝ}

variable {r : ℝ≥0} {U : Set X}

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem extend_chart (hu : MeasurableSet U) (hf : ContinuousOn F U)
    (hi : InjOn F U) {u : X → ℝ} (hm : Measurable u) :
    ∃ t : E → ℝ, Measurable t ∧ ∀ x ∈ U, t (F x) = u x := by
  letI := hu.standardBorel
  have he : MeasurableEmbedding (fun x : U => F x) :=
    (continuousOn_iff_continuous_restrict.mp hf).measurable.measurableEmbedding
      (injOn_iff_injective.mp hi)
  obtain ⟨t,ht,hte⟩ := he.exists_measurable_extend
    (hm.comp measurable_subtype_coe) (fun _ => inferInstance)
  exact ⟨t,ht,fun x hx => congrFun hte ⟨x,hx⟩⟩

omit [PolishSpace X] in
theorem transfer_sq (h : Compare μ U F r) (hu : MeasurableSet U) (hf : ContinuousOn F U)
    {t : E → ℝ} (ht : Measurable t) {e : X → ℝ} (he : Integrable e μ)
    (hp : 0 ≤ᵐ[μ] e) (ha : ∀ x ∈ U, (t (F x))^2 ≤ e x) :
    MemLp t 2 (volume.restrict (F '' U)) ∧
      sq (volume.restrict (F '' U)) t ≤ r * ∫ x, e x ∂μ := by
  let ν := μ.restrict U
  have hm : AEMeasurable F ν := hf.aemeasurable hu
  have hw : AEStronglyMeasurable (t ∘ F) ν :=
    (ht.comp_aemeasurable hm).aestronglyMeasurable
  have hb : (fun x => (t (F x))^2) ≤ᵐ[ν] e := (ae_restrict_mem hu).mono (fun x hx => ha x hx)
  have hi : Integrable (fun x => (t (F x))^2) ν := by
    refine he.restrict.mono' (hw.pow 2) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_sq]
    exact hx
  have hl : MemLp t 2 (Measure.map F ν) :=
    (memLp_map_measure_iff ht.aestronglyMeasurable hm).mpr ((memLp_two_iff_integrable_sq hw).mpr hi)
  obtain ⟨h₁,h₂⟩ := control (h.map hu hf).2 hl
  refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left ?_ r.coe_nonneg)⟩
  unfold sq
  rw [integral_map hm hl.integrable_sq.aestronglyMeasurable]
  exact (integral_mono_ae hi he.restrict hb).trans (setIntegral_le_integral he hp)

omit [PolishSpace X] in
theorem transfer_ae (h : Compare μ U F r) (hu : MeasurableSet U) (hf : ContinuousOn F U)
    (hm : MeasurableSet (F '' U)) {P : E → Prop} (hp : ∀ᵐ z ∂volume.restrict (F '' U), P z) :
    ∀ᵐ x ∂μ.restrict U, P (F x) := by
  have h₁ := (h.map hu hf).1
  have hv : ∀ᵐ y ∂Measure.map F (μ.restrict U), P y := by
    have hi : ∀ᵐ y ∂Measure.map F (μ.restrict U), y ∈ F '' U := by
      exact (ae_map_iff (hf.aemeasurable hu) hm).mpr
        ((ae_restrict_mem hu).mono fun _ hx => mem_image_of_mem F hx)
    have hh := (ae_restrict_iff' hm).mp hp
    have hx : ∀ᵐ z ∂Measure.map F (μ.restrict U), z ∈ F '' U → P z :=
      ae_mono h₁ (Measure.ae_smul_measure hh _)
    filter_upwards [hi,hx] with z hz he using he hz
  exact ae_of_ae_map (hf.aemeasurable hu) hv

end BoundaryArea.Flat
end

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
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core104Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable {K : Set E} {U : Set M} {L : ℝ}

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem interior_rep (u : Potential M) (hp : x ∈ (φ p).source) (hi : x ∈ (I8).interior M) :
    ContDiffAt ℝ 3 (rep u.val p) (φ p x) := by
  let D := φ x ∘ (φ p).symm
  have h : ContDiffAt ℝ 3 D (φ p x) :=
    (change_smooth hp (mem_extChartAt_source _)).contDiffAt
      (mem_interior_iff_mem_nhds.mp (interior_chart hp hi))
  have he : D (φ p x) = φ x x := by unfold D; rw [Function.comp_apply,(φ p).left_inv hp]
  have hu : ContDiffAt ℝ 3 (rep u.val x) (D (φ p x)) := he.symm ▸ u.inside _ hi
  have ht : ContinuousAt (φ p).symm (φ p x) := continuousAt_extChartAt_symm'' ((φ p).map_source hp)
  have hs : ∀ᶠ z in 𝓝 (φ p x), (φ p).symm z ∈ (φ x).source :=
    ht.eventually ((isOpen_extChartAt_source x).eventually_mem
      (by rw [(φ p).left_inv hp]; exact mem_extChartAt_source _))
  apply (hu.comp _ h).congr_of_eventuallyEq
  filter_upwards [hs] with z hz
  simp only [rep,D,Function.comp_apply,(φ x).left_inv hz]

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem directional_speed (u : Potential M) (hp : x ∈ (φ p).source) (hi : x ∈ (I8).interior M)
    (he : EqOn g (metricIn I8 p) S) (hm : MetricAt g (φ p x)) (v : E) :
    (Flat.D v (rep u.val p) (φ p x))^2 ≤ speed u x * g (φ p x) v v := by
  have h : Covers u p x g (rep u.val p) := ⟨hp,he,hm,interior_rep u hp hi,EventuallyEq.rfl⟩
  let w := grad g (rep u.val p) (φ p x)
  obtain ⟨N,hN⟩ := normalized x
  let T := tangentCoordChange I8 p x x
  have hx := covers_inside u hi
  have h₁ (a b : E) : g (φ p x) a b = inner ℝ (N.symm (T a)) (N.symm (T b)) := by
    rw [← hN,N.apply_symm_apply,N.apply_symm_apply,h.pair hx]
  have h₂ : speed u x = g (φ p x) w w := by
    unfold w
    rw [h.pair hx,← h.grad_move hx]
    rfl
  have h₃ : Flat.D v (rep u.val p) (φ p x) = g (φ p x) w v := by
    unfold w; rw [grad_eq hm.pos]; rfl
  rw [h₂,h₃,h₁,h₁,h₁,pow_two]
  exact real_inner_mul_inner_self_le _ _
end Body


end BoundaryArea.Eight
end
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
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core106Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable {K : Set E} {U : Set M} {L : ℝ}

variable {r : ℝ≥0} {C : ℝ}

omit [IsRiemannianManifold I8 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem chart_L2 (hu : MeasurableSet U) (hp : U ⊆ (φ p).source)
    (hm : Compare (physical M) U (φ p) r)
    (hf : Measurable f) {y : M → ℝ} (hy : MemLp y 2 (physical M))
    (he : ∀ x ∈ U, f (φ p x) = y x) :
    MemLp f 2 (volume.restrict (φ p '' U)) ∧
    sq (volume.restrict (φ p '' U)) f ≤ r*sq (physical M) y := by
  refine transfer_sq hm hu (fun x hx => (continuousAt_extChartAt' (hp hx)).continuousWithinAt)
    hf hy.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _) ?_
  intro x hx
  rw [he x hx]

omit [IsRiemannianManifold I8 M] [CompactSpace M] in
theorem chart_speed (hu : MeasurableSet U) (hp : U ⊆ (φ p).source ∩ (I8).interior M)
    (hm : Compare (physical M) U (φ p) r) (hg : EqOn g (metricIn I8 p) S)
    (hj : ∀ x ∈ U, MetricAt g (φ p x)) (hd : ∀ x ∈ U, ‖g (φ p x)‖ ≤ C)
    (hc' : 0 ≤ C) (hs : Integrable (speed u) (physical M)) (v : E) :
    MemLp (Flat.D v (rep u.val p)) 2 (volume.restrict (φ p '' U)) ∧
    sq (volume.restrict (φ p '' U)) (Flat.D v (rep u.val p)) ≤
      r*((C*‖v‖*‖v‖)*(∫ x, speed u x ∂physical M)) := by
  rw [← integral_const_mul]
  refine transfer_sq hm hu (fun x hx => (continuousAt_extChartAt' (hp hx).1).continuousWithinAt)
    (measurable_D _ _) (hs.const_mul _) ?_ ?_
  · filter_upwards [physical_inside (M:=M)] with x hx
    exact mul_nonneg (by positivity) (speed_pos u hx)
  intro x hx
  refine (directional_speed u (hp hx).1 (hp hx).2 hg (hj x hx) v).trans ?_
  rw [mul_comm (speed u x)]
  apply mul_le_mul_of_nonneg_right _ (speed_pos u (hp hx).2)
  exact (le_abs_self _).trans (((g (φ p x)).le_opNorm₂ v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd x hx) (norm_nonneg _))
      (norm_nonneg _)))
end Body


end BoundaryArea.Eight
end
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
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core107Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable {K : Set E} {U : Set M} {L : ℝ}

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem chart_smooth (hp : U ⊆ (φ p).source ∩ (I8).interior M) (ho : IsOpen (φ p '' U))
    (he : ∀ x ∈ U, f (φ p x) = u.val x) (z : E) (hz : z ∈ φ p '' U) :
    ContDiffAt ℝ 3 f z ∧ ∀ v, Flat.D v f z = Flat.D v (rep u.val p) z := by
  have hj : f =ᶠ[𝓝 z] rep u.val p := by
    filter_upwards [ho.mem_nhds hz] with t ht
    obtain ⟨x,hx,rfl⟩ := ht
    rw [he x hx,rep,Function.comp_apply,(φ p).left_inv (hp hx).1]
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨(interior_rep u (hp hx).1 (hp hx).2).congr_of_eventuallyEq hj,fun v => ?_⟩
  rw [Flat.D,Flat.D,hj.fderiv_eq]

theorem factor_bound {a b d e K R ε : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hK : 0 ≤ K) (hr : 0 ≤ R) (ha : a ≤ R * (K * d)) (hb : b ≤ R * e)
    (hs : e+d < ε / (3*R*K+6*R+1)) : 3*a+6*b < ε := by
  have h := (lt_div_iff₀ (by positivity)).mp hs
  linarith only [ha,hb,h,he,hd,mul_nonneg hr hd,mul_nonneg (mul_nonneg hr hK) he]
end Body


end BoundaryArea.Eight
end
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
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance core108Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1)

open Flat
variable [Nonempty ((I8).boundary M)]

variable [IsManifold I8 ∞ M]
variable {y : Sq (physical M)}

variable {U : Set M}

variable {r : ℝ≥0} {C : ℝ}

theorem single_patch (hy : Ann hc y) (hu : MeasurableSet U)
    (hp : U ⊆ (φ p).source ∩ (I8).interior M)
    (ho : IsOpen (φ p '' U)) (hconv : Convex ℝ (φ p '' U))
    (hm : Compare (physical M) U (φ p) r) (hg : EqOn g (metricIn I8 p) S)
    (hj : ∀ x ∈ U, MetricAt g (φ p x)) (hd : ∀ x ∈ U, ‖g (φ p x)‖ ≤ C)
    (hc' : 0 ≤ C) :
    ∃ c : ℝ, ∀ᵐ x ∂(physical M).restrict U, y x = c := by
  have ht : U ⊆ (φ p).source := hp.trans inter_subset_left
  have hi := (φ p).injOn.mono ht
  have hf : ContinuousOn (φ p) U := fun _ h => (continuousAt_extChartAt' (ht h)).continuousWithinAt
  obtain ⟨w,hw,h₀⟩ := extend_chart hu hf hi (Lp.stronglyMeasurable y).measurable
  have h₁ := (chart_L2 hu ht hm hw (Lp.memLp y) h₀).1
  have h₂ : NearConst w (φ p '' U) := by
    intro v ε hε
    obtain ⟨u,ha,hb,hs⟩ := small_energy hc hy
      (show 0 < ε / (3*(r:ℝ)*(C*‖v‖*‖v‖)+6*r+1) by positivity)
    obtain ⟨f,hf',he⟩ := extend_chart hu hf hi (continuous_value hc u).measurable
    have h₃ := chart_smooth hp ho he
    have he' : Flat.D v f =ᵐ[volume.restrict (φ p '' U)] Flat.D v (rep u.val p) :=
      (ae_restrict_mem ho.measurableSet).mono fun z hz => (h₃ z hz).2 v
    obtain ⟨h₄,h₅⟩ := chart_speed hu hp hm hg hj hd hc' hb v
    obtain ⟨h₆,h₇⟩ := chart_L2 hu ht hm (hf'.sub hw) ha
      (fun x hx => by simp only [he x hx,h₀ x hx])
    refine ⟨f,fun z hz => (h₃ z hz).1,h₄.ae_eq he'.symm,h₆,?_⟩
    rw [sq_congr he']
    have h₈ : 0 ≤ ∫ x, speed u x ∂physical M :=
      integral_nonneg_of_ae ((physical_inside (M:=M)).mono fun _ hx => speed_pos u hx)
    exact factor_bound h₈ (sq_nonneg' _ _) (by positivity) r.coe_nonneg h₅ h₇ hs
  obtain ⟨c,hc₁⟩ := local_const ho.measurableSet hconv hw h₁ h₂
  refine ⟨c,?_⟩
  filter_upwards [transfer_ae hm hu hf ho.measurableSet hc₁,ae_restrict_mem hu] with x hx h
  exact (h₀ x h).symm.trans hx
end Body


end BoundaryArea.Eight
end
