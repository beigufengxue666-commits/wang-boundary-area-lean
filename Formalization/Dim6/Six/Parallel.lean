import Six.Weighted
import Six.Endpoint


/-! ## SliceArea -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 截面比较的六维面积与等号刚性入口。 -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Six
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 6) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

variable {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}


def IndexCover.admissible (s : IndexCover c b p) : Prop :=
  ∀ u, (s.D u).det ≠ 0 → 0 < 2*half (p,s.X u) ∧
    0 < b (p,s.X u) ∧ b (p,s.X u) ≤ 1 ∧ s.J u ≤ (2*half (p,s.X u))^5

def IndexCover.hasSlices (s : IndexCover c b p) : Prop :=
  Collar.Slices (directions 5 c) (fun u => |(s.D u).det|)
    (fun u => 2*half (p,s.X u)) (fun u => b (p,s.X u))

theorem IndexCover.by_slices (s : IndexCover c b p)
    [IsFiniteMeasure (surface (I.boundary M))]
    (h : s.admissible) (a : s.hasSlices) :
    (surface (I.boundary M)).real univ ≤ 2 * (directions 5 c).real univ ∧
    ((surface (I.boundary M)).real univ = 2 * (directions 5 c).real univ →
      (∀ᵐ x ∂surface (I.boundary M), half (p,x) = b (p,x)) ∧
      ∀ᵐ u ∂directions 5 c, (s.D u).det ≠ 0 ∧ s.J u = (2*half (p,s.X u))^5) := by
  haveI := dim_six
  haveI := dir_finite (m:=5) c
  haveI : Nonempty Dir := ⟨c⟩
  have hf : surface (I.boundary M) =
      Measure.map s.X ((directions 5 c).withDensity (jacWeight s.D)) :=
    s.localMap.formula (m:=5) (by simp [Space]) (facing_open c).measurableSet s.inward s.full
  obtain ⟨hi,he⟩ := Collar.total_mass s.localMap.mx s.localMap.mw (fun _ => abs_nonneg _) hf
  obtain ⟨h₁,h₂⟩ := Collar.Slices.estimate a hi (fun _ => abs_nonneg _)
    (fun u hu => h u (abs_pos.mp hu))
  rw [he] at h₁ h₂
  refine ⟨h₁,fun heq => ⟨?_,?_⟩⟩
  · filter_upwards [Collar.transfer s.localMap hf s.full (h₂ heq)] with x hx
    obtain ⟨u,_,rfl,_,hu,_⟩ := hx
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hu
  · filter_upwards [h₂ heq] with u hu
    exact ⟨abs_pos.mp hu.1,hu.2.2⟩

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped Manifold ENNReal
namespace BoundaryArea.Six
open Radial Rigidity Intrinsic Angle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 6) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]

variable [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]

variable {b : I.boundary M × I.boundary M → ℝ} {c : Dir} {p : I.boundary M}

theorem slice_pole [IsFiniteMeasure (surface (I.boundary M))]
    (hs : ShortCharts (I.interior M))
    (s : ∀ p, IndexCover c b p)
    (hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices)
    (he : (surface (I.boundary M)).real univ = 2 * (directions 5 c).real univ) :
    Round (I.interior M) (c:Space 6) := by
  haveI := dim_six
  haveI : NeZero (surface (I.boundary M)) := ⟨by
    intro h₀
    have hp := angle_positive c
    rw [← he,h₀] at hp
    simp at hp⟩
  have hh := fun p => ((s p).by_slices (h p) (a p)).2 he
  obtain ⟨p,_,T,hd,ht⟩ := dense_angle (μ:=surface (I.boundary M)) (b:=b) hg fun p _ => (hh p).1
  let f := (s p).flow.fan hs (Angle.unit c)
  apply f.round _ ((s p).flow.charts hs (Angle.unit c))
  apply f.all_good (fun u : Dir => (u:Space 6)) (dir_support (m:=5) c)
  filter_upwards [(hh p).2] with u hu
  exact (s p).rigid u hu.1 ((s p).extend_angle hd ht u hu.1) hu.2 hs

theorem slice_area6 {ι : Type*} [Countable ι]
    (e : Parametrization (I.boundary M) 5 ι) [Nonempty (I.boundary M)] (hs : ShortCharts (I.interior M))

    (s : ∀ p, IndexCover c b p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices) :
    let A := (μH[(5:ℝ)] (I.boundary M)).toReal
    let areaSphere := (μH[(5:ℝ)] (sphere (0:Space 6) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt (I.interior M) (0:Space 6) 1) := by
  haveI := dim_six
  haveI := dir_finite (m:=5) c
  haveI : CompactSpace (I.boundary M) := by
    have h : IsClosed (I.boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := e.finite
  let z := Classical.choice (inferInstance : Nonempty (I.boundary M))
  have hg : ∀ᵐ p ∂surface (I.boundary M), HasChart p := by
    filter_upwards [(s z).full] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact (s z).at_endpoint u hu
  have hp := ((s z).by_slices (h z) (a z)).1
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have hareaSphere : 2*(directions 5 c).real univ = (μH[(5:ℝ)] (sphere (0:Space 6) 1)).toReal :=
    by simpa using half_area (m:=5) c
  have hi : Round (I.interior M) (c:Space 6) ↔ RoundAt (I.interior M) (0:Space 6) 1 := by
    simpa using round_scale (c := (c:Space 6)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.trans_eq hareaSphere),?_,?_⟩
  · intro he
    exact hi.mp (slice_pole hs s hg h a (ha.trans (he.trans hareaSphere.symm)))
  · intro h
    have he := (hi.mpr h).hausdorff 5
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he


end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]

    [IsRiemannianManifold I6 M]

variable [CompactSpace M]
local instance comparisonTwoP3 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height6.boundaryForm M).lower 1) (c : Dir) (p : (I6).boundary M)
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

theorem density_inward (hr : RicciSign I6 M) :
    0 < ℓ₀ ∧ 0 < b₀ (p,X₀ u) ∧ b₀ (p,X₀ u) ≤ 1 ∧
    |(D₀ p u).det| * b₀ (p,X₀ u) ≤ ℓ₀^5 ∧
    ∀ s ∈ Ioo 0 ℓ₀, (s/ℓ₀)^5 * (|(D₀ p u).det| * b₀ (p,X₀ u)) ≤
      ((J₀).v.J s).det := by
  let w := geometricLink hc c p u h
  let d := radialSolution hc c p u h
  have ht : 0 < half (p,X₀ u) := pos_of_mul_pos_right d.length (by norm_num)
  have hx : p ≠ X₀ u := by
    intro hx
    have he : dist p (X₀ u) = 0 := dist_eq_zero.mpr hx
    change 0 < dist p (X₀ u)/2 at ht
    rw [he,zero_div] at ht
    exact (lt_irrefl _ ht)
  have hb := cosine_pos hc c D₀ hx
  have hd : w.D.det ≠ 0 := by
    apply abs_pos.mp
    rw [w.volume]
    exact abs_pos.mpr h
  have hk (s) (hs : s ∈ Ioo 0 (2*half (p,X₀ u))) : 0 ≤ (d.v.K s).trace := by
    rw [d.curvature]
    exact d.trace_nonneg hr (Ioo_subset_Icc_self hs)
  have hu : b₀ (p,X₀ u) ≤ 1 := by
    have h₀ : 0 ≤ w.e.V ⬝ᵥ w.e.V := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith only [h₀,w.e.unit]
  have hreg := d.v.regular (d.second hc) (w.e.blocks.regular hb hd)
  have hh := d.v.regular_exit ht hb hu (d.second hc) hk w.e.blocks hd
  let F := d.v.frame hreg
  have he : |w.D.det| * b₀ (p,X₀ u) = (d.v.J ℓ₀).det := (eq_div_iff hb.ne').mp hh.det
  rw [w.volume] at he
  have hJ (s : ℝ) : (d.v.J s).det = s^5 * F.density s := by
    rw [← F.jac_det]
    unfold F
    rw [d.v.original_jac]
  have hl := d.length
  refine ⟨hl,hb,hu,?_,?_⟩
  · rw [he,hJ]
    exact mul_le_of_le_one_right (pow_pos hl 5).le (F.density_le hk ⟨hl.le,le_rfl⟩)
  intro s hs
  change _ ≤ (d.v.J s).det
  rw [he,hJ,hJ]
  have h₁ := F.density_anti hk (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hl.le) hs.2.le
  rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_pos hl 5).ne']
  exact mul_le_mul_of_nonneg_left h₁ (pow_pos hs.1 5).le

end ExitCoordinates
end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]

    [IsRiemannianManifold I6 M]

variable [CompactSpace M]
local instance comparisonTwoP4 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height6.boundaryForm M).lower 1) (c : Dir) (p : (I6).boundary M)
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

end ExitCoordinates
open ExitCoordinates

def innerSlices : Prop :=
  Collar.Slices (directions 5 c) (fun u => |(D₀ p u).det|)
    (fun u => 2*half (p,X₀ u)) (fun u => b₀ (p,X₀ u))

variable [MeasurableSpace M] [BorelSpace M]

theorem area_from_slices6 [Nonempty ((I6).boundary M)] (hr : RicciSign I6 M)
    (hs : ∀ q, innerSlices hc c q) :
    let A := (μH[(5:ℝ)] ((I6).boundary M)).toReal
    let areaSphere := (μH[(5:ℝ)] (sphere (0:Space 6) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I6).interior M) (0:Space 6) 1) := by
  apply slice_area6 (finiteCharts M) (wall_short hc)
    (fun q => comparisonCover hc c q (geometricLink hc c q) hr (flat_pull hc c q))
  · intro q v hv
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := density_inward hc c q v hv hr
    exact ⟨h₁,h₂,h₃,h₄⟩
  · exact hs

end BoundaryArea.Six
end
end

/-! ## FermiNormal -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 度量对偶给出内单位法向。法向流的高斯恒等式，包括时间和任意横向参数。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

def up (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  ContinuousLinearMap.inverse (g x) h

def spanNorm (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  Real.sqrt (h (up g h x))

def inward (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) :=
  (spanNorm g h x)⁻¹ • up g h x

variable [FiniteDimensional ℝ E]

theorem up_eq (hg : Positive (g x)) : g x (up g h x) = h := by
  obtain ⟨e,he⟩ := hg.equiv
  unfold up
  rw [he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem up_pos (hg : Positive (g x)) (hh : h ≠ 0) : 0 < h (up g h x) := by
  have hu := up_eq (h:=h) hg
  have hn : up g h x ≠ 0 := by
    intro he;rw [he,map_zero] at hu;exact hh hu.symm
  have hp := hg.pos _ hn
  rwa [hu] at hp

theorem span_pos (hg : Positive (g x)) (hh : h ≠ 0) : 0 < spanNorm g h x :=
  Real.sqrt_pos.mpr (up_pos hg hh)

theorem inward_pair (hg : Positive (g x)) (v : E) :
    g x (inward g h x) v = (spanNorm g h x)⁻¹ * h v := by
  rw [inward,map_smul,up_eq hg,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem inward_height (hg : Positive (g x)) (hh : h ≠ 0) :
    h (inward g h x) = spanNorm g h x := by
  have hp := span_pos hg hh
  have he : (spanNorm g h x)^2 = h (up g h x) := Real.sq_sqrt (up_pos hg hh).le
  rw [inward,map_smul,smul_eq_mul,← he]
  field_simp

theorem unit (hg : Positive (g x)) (hh : h ≠ 0) :
    g x (inward g h x) (inward g h x) = 1 := by
  rw [inward_pair hg,inward_height hg hh,inv_mul_cancel₀ (span_pos hg hh).ne']

theorem inward_smooth (hg : MetricAt g x) (hh : h ≠ 0) :
    ContDiffAt ℝ 2 (inward g h) x := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := hg.pos.equiv
  have ha : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (g x) := by
    rw [he]
    exact contDiffAt_map_inverse e
  have hu : ContDiffAt ℝ 2 (up g h) x :=
    (ha.comp x hg.smooth).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ 2 (spanNorm g h) x :=
    (h.contDiff.contDiffAt.comp x hu).sqrt (up_pos hg.pos hh).ne'
  exact (hs.inv (span_pos hg.pos hh).ne').smul hu

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

abbrev timeDir (E : Type*) [Zero E] : E × ℝ := (0,1)
variable {c : E × ℝ → E} {w : E × ℝ}

theorem time_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hd : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t => f (w.1,t)) (partialD (timeDir E) f w) w.2 := by
  have hl : HasDerivAt (fun s : ℝ => (w.1,s)) (timeDir E) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' w.2)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq _ hl rfl

structure NormalAt (g : E → Form E) (h : E →L[ℝ] ℝ) (c : E × ℝ → E)
    (w : E × ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 c w
  metric : MetricAt g (c w)
  geo : nabla g c (timeDir E) (partialD (timeDir E) c) w = 0
  start : c (w.1,0) = w.1
  speed : partialD (timeDir E) c (w.1,0) = inward g h w.1

variable [FiniteDimensional ℝ E]

theorem normal_flow (hg : MetricAt g x) (hd : ContDiffAt ℝ 3 g x) (hh : h ≠ 0) :
    ∃ c : E × ℝ → E, ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w := by
  obtain ⟨Φ,hΦ⟩ := geodesic_flow (n:=2) (by decide) hg.pos (by norm_num;exact hd) (inward g h x)
  let p := fun w : E × ℝ => ((w.1,inward g h w.1),w.2)
  let c := fun w => (Φ (p w)).1
  let V := fun w => (Φ (p w)).2
  have hi : ContDiffAt ℝ 2 (fun w : E × ℝ => inward g h w.1) (x,0) :=
    (inward_smooth hg hh).comp (x,(0:ℝ)) contDiffAt_fst
  have hp : ContDiffAt ℝ 2 p (x,0) :=
    (contDiffAt_fst.prodMk hi).prodMk contDiffAt_snd
  have hs : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ 2 c w ∧
      c (w.1,0) = w.1 ∧ V (w.1,0) = inward g h w.1 ∧
      partialD (timeDir E) c w = V w ∧ nabla g c (timeDir E) V w = 0 := by
    filter_upwards [hp.eventually (by simp),hp.continuousAt.eventually hΦ] with w ha hb
    have hc : ContDiffAt ℝ 2 c w := (hb.1.comp w ha).fst
    have hv : ContDiffAt ℝ 2 V w := (hb.1.comp w ha).snd
    have h₁ : partialD (timeDir E) c w = V w :=
      (time_deriv (hc.differentiableAt (by norm_num))).unique hb.2.2.1
    have h₂ : partialD (timeDir E) V w = -gamma g (c w) (V w) (V w) :=
      (time_deriv (hv.differentiableAt (by norm_num))).unique hb.2.2.2
    exact ⟨hc,congrArg Prod.fst hb.2.1,congrArg Prod.snd hb.2.1,h₁,by rw [nabla,h₂,h₁,neg_add_cancel]⟩
  have ht : Tendsto c (𝓝 (x,(0:ℝ))) (𝓝 x) := by
    have he : c (x,0) = x := hs.self_of_nhds.2.1
    simpa only [he] using hs.self_of_nhds.1.continuousAt.tendsto
  have ho : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  refine ⟨c,?_⟩
  filter_upwards [hs,ht.eventually hg.eventually,ho.eventually hs,eventually_eventually_nhds.mpr hs]
    with w hw hm h₀ hloc
  have he : partialD (timeDir E) c =ᶠ[𝓝 w] V := hloc.mono fun _ a => a.2.2.2.1
  exact ⟨hw.1,hm,by rw [nabla_local he g c,hw.2.2.2.2],hw.2.1,h₀.2.2.2.1.trans hw.2.2.1⟩

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

variable {c : E × ℝ → E} {w : E × ℝ}
local notation "τ" => timeDir E

omit [NormedSpace ℝ E] in
theorem slices_const {ι : Type*} {D : ι → E × ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (z.1,t)) 0 z.2) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ i, D i z = D i (z.1,0) := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds (x,(0:ℝ)) hr] with z hz
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  intro i
  have hd (s : ℝ) (hs : s ∈ ball (0:ℝ) r) : HasDerivAt (fun t => D i (z.1,t)) 0 s :=
    hb (z.1,s) (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hz.1,hs⟩) i
  apply (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero (f:=fun t => D i (z.1,t))
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) _ (show z.2 ∈ ball 0 r from hz.2)
      (mem_ball_self hr)
  intro s hs
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)]
  ext
  simp [← deriv_fderiv,(hd s hs).deriv]


variable [FiniteDimensional ℝ E]

theorem speed_one (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (hh : h ≠ 0) :
    pairing g c (partialD τ c) (partialD τ c) =ᶠ[𝓝 (x,(0:ℝ))] fun _ => 1 := by
  let V := partialD τ c
  let D := fun (_ : Unit) => pairing g c V V
  have hd : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (w.1,t)) 0 w.2 := by
    filter_upwards [hc] with w hw
    intro i
    have h₁ := hw.smooth.differentiableAt (by norm_num)
    have h₂ := (partialD_smooth τ hw.smooth).differentiableAt le_rfl
    have he := time_deriv (pairing_diff hw.metric h₁ h₂ h₂)
    rw [first_energy hw.metric h₁ h₂,hw.geo,map_zero,ContinuousLinearMap.zero_apply,zero_add] at he
    exact he
  have hm : MetricAt g x := by
    have he : c (x,0) = x := hc.self_of_nhds.start
    exact he ▸ hc.self_of_nhds.metric
  filter_upwards [slices_const hd,hc,(continuous_fst.tendsto (x,(0:ℝ))).eventually hm.eventually]
    with w hw hn hg
  change D () w = 1
  rw [hw ()]
  unfold D pairing V
  rw [hn.start,hn.speed,unit hg.pos hh]

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

variable {c : E × ℝ → E} {w : E × ℝ}
local notation "τ" => timeDir E

theorem start_diff (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (i : E × ℝ) :
    partialD i c (x,0) = i.1 + i.2 • inward g h x := by
  let l := ContinuousLinearMap.inl ℝ E ℝ
  have he : c ∘ l =ᶠ[𝓝 x] id := by
    filter_upwards [l.continuous.continuousAt.eventually hc] with z hz
    exact hz.start
  have hd := ((hc.self_of_nhds.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp x
    l.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hv : fderiv ℝ c (x,0) (l i.1) = i.1 :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) i.1
  have ha : l i.1 + i.2 • τ = i := by ext <;> simp [l,timeDir]
  have hb : fderiv ℝ c (x,0) τ = inward g h x := hc.self_of_nhds.speed
  unfold partialD
  conv => lhs;arg 2; rw [← ha]
  rw [map_add,map_smul,hv,hb]

variable [FiniteDimensional ℝ E]

theorem gauss (hc : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w) (hh : h ≠ 0) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i : E × ℝ,
      g (c w) (partialD τ c w) (partialD i c w) =
        (spanNorm g h w.1)⁻¹ * h i.1 + i.2 := by
  let V := partialD τ c
  let D := fun i => pairing g c V (partialD i c)
  have hd : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ i, HasDerivAt (fun t => D i (w.1,t)) 0 w.2 := by
    filter_upwards [hc,eventually_eventually_nhds.mpr (speed_one hc hh)] with w hw hs
    intro i
    have h₁ := hw.smooth.differentiableAt (by norm_num)
    have h₂ := (partialD_smooth τ hw.smooth).differentiableAt le_rfl
    have h₃ := (partialD_smooth i hw.smooth).differentiableAt le_rfl
    have h₄ : pairing g c (partialD τ c) (partialD τ c) =ᶠ[𝓝 w] fun _ => (1:ℝ) := hs
    have h₅ : partialD i (pairing g c (partialD τ c) (partialD τ c)) w = 0 := by
      rw [partialD,h₄.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]
    rw [first_energy hw.metric h₁ h₂] at h₅
    have he := time_deriv (pairing_diff hw.metric h₁ h₂ h₃)
    rw [pairing_rule hw.metric h₁ h₂ h₃,hw.geo,map_zero,ContinuousLinearMap.zero_apply,zero_add,
      exchange hw.metric hw.smooth τ i,hw.metric.pos.symm,
      show g (c w) (nabla g c i (partialD τ c) w) (partialD τ c w) = 0 by linarith] at he
    exact he
  have ho : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  filter_upwards [slices_const hd,ho.eventually (eventually_eventually_nhds.mpr hc),hc]
    with w hw hs hn
  intro i
  have hm : MetricAt g w.1 := by
    have h₀ : NormalAt g h c (w.1,0) := hs.self_of_nhds
    rw [← hn.start]
    exact h₀.metric
  change D i w = _
  rw [hw i]
  unfold D pairing V
  rw [hn.start,hn.speed,start_diff hs,map_add,map_smul,smul_eq_mul,unit hm.pos hh,mul_one,
    inward_pair hm.pos]

end Fermi
end BoundaryArea.LC
end
end

/-! ## FermiChart -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 有符号深度与垂足。由法向坐标的逆映射证明梯度、协变 Hessian 与单位法向之间的恒等式。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

variable {c : E × ℝ → E} {w : E × ℝ}
local notation "τ" => timeDir E

def split (h : E →L[ℝ] ℝ) (d : E) : E →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.id ℝ E) - h.smulRight d).prod h

theorem split_wall {d : E} (hx : h x = 0) : split h d x = (x,0) := by
  simp [split,hx]

theorem split_plane {d : E} (hd : h d = 1) (z : E) : h (split h d z).1 = 0 := by
  simp [split,map_sub,map_smul,hd]

theorem split_left {d : E} (hd : h d = 1) (hx : h x = 0) (t : ℝ) :
    split h d (x + t • d) = (x,t) := by
  simp [split,map_add,map_smul,hd,hx]

structure Tube (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) where
  c : E × ℝ → E
  u : E → E × ℝ
  hh : h ≠ 0
  wall : h x = 0
  center : u x = (x,0)
  normal : ∀ᶠ w in 𝓝 (x,(0:ℝ)), NormalAt g h c w
  smooth : ContDiffAt ℝ 2 u x
  right : ∀ᶠ y in 𝓝 x, c (u y) = y ∧ h (u y).1 = 0
  left : ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → u (c w) = w

variable [FiniteDimensional ℝ E]

theorem tube (hg : MetricAt g x) (hs : ContDiffAt ℝ 3 g x) (hh : h ≠ 0) (hx : h x = 0) :
    Nonempty (Tube g h x) := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨c,hc⟩ := normal_flow hg hs hh
  let d := (spanNorm g h x)⁻¹ • inward g h x
  have hd : h d = 1 := by
    unfold d
    rw [map_smul,smul_eq_mul,
      inward_height hg.pos hh,inv_mul_cancel₀ (span_pos hg.pos hh).ne']
  let l := split h d
  let f := c ∘ l
  have hl : l x = (x,0) := split_wall hx
  have hf : f x = x := by rw [show f x = c (l x) from rfl,hl];exact hc.self_of_nhds.start
  have hc' : ContDiffAt ℝ 2 c (l x) := hl.symm ▸ hc.self_of_nhds.smooth
  have hf' : ContDiffAt ℝ 2 f x := hc'.comp x l.contDiff.contDiffAt
  let A := fderiv ℝ f x
  have ha (v : E) : A v = (l v).1 + h v • inward g h x := by
    have hf₁ := (hc'.differentiableAt (by norm_num)).hasFDerivAt.comp x l.hasFDerivAt
    change fderiv ℝ (c ∘ l) x v = _
    rw [hf₁.fderiv,ContinuousLinearMap.comp_apply,hl]
    exact start_diff hc (l v)
  have hi : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro v hv
    change A v = 0 at hv
    rw [ha] at hv
    have he := congrArg h hv
    rw [map_add,split_plane hd,map_smul,smul_eq_mul,inward_height hg.pos hh,map_zero,zero_add] at he
    have hz := (mul_eq_zero.mp he).resolve_right (span_pos hg.pos hh).ne'
    rw [show l v = (v,0) from split_wall hz,hz,zero_smul,add_zero] at hv
    exact hv
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt f (L : E →L[ℝ] E) x := (hf'.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let e := hf'.toOpenPartialHomeomorph f hA hn
  have he : x ∈ e.source := hf'.mem_toOpenPartialHomeomorph_source hA hn
  have hfx : e x = x := hf
  have hi' : ContDiffAt ℝ 2 e.symm (f x) := hf'.to_localInverse hA hn
  rw [hf] at hi'
  have hi₀ : e.symm x = x := (congrArg e.symm hfx.symm).trans (e.left_inv he)
  refine ⟨⟨c,l ∘ e.symm,hh,hx,by rw [Function.comp_apply,hi₀,hl],hc,
    l.contDiff.contDiffAt.comp _ hi',?_,?_⟩⟩
  · have htar : x ∈ e.target := hfx ▸ e.map_source he
    filter_upwards [e.open_target.mem_nhds htar] with y hy
    exact ⟨e.right_inv hy,split_plane hd _⟩
  · let R := fun w : E × ℝ => w.1 + w.2 • d
    have hR : ContinuousAt R (x,0) := by unfold R;fun_prop
    have hr : R (x,0) = x := by simp [R]
    filter_upwards [hR.eventually (e.open_source.eventually_mem (hr.symm ▸ he : R (x,0) ∈ e.source))]
      with w hw
    intro hw₀
    have heq : l (R w) = w := split_left hd hw₀ _
    have hw' : c w = e (R w) := congrArg c heq.symm
    rw [Function.comp_apply,hw',e.left_inv hw,heq]

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

def depth (y : E) := (d.u y).2
def foot (y : E) := (d.u y).1
def normalField (y : E) := partialD τ d.c (d.u y)

theorem depth_center : d.depth x = 0 := by rw [depth,d.center]
theorem foot_center : d.foot x = x := by rw [foot,d.center]

theorem limit : Tendsto d.u (𝓝 x) (𝓝 (x,(0:ℝ))) := by
  simpa only [d.center] using d.smooth.continuousAt.tendsto

theorem depth_smooth : ContDiffAt ℝ 2 d.depth x := d.smooth.snd
theorem foot_smooth : ContDiffAt ℝ 2 d.foot x := d.smooth.fst
theorem field_smooth : ContDiffAt ℝ 1 d.normalField x := by
  have ha : ContDiffAt ℝ 2 d.c (d.u x) := by rw [d.center]; exact d.normal.self_of_nhds.smooth
  exact (partialD_smooth τ ha).comp _ (d.smooth.of_le (by norm_num))

include d in
theorem metric : MetricAt g x := by
  have ha : d.c (x,0) = x := d.normal.self_of_nhds.start
  exact ha ▸ d.normal.self_of_nhds.metric

theorem on_wall : ∀ᶠ y in 𝓝 x, h y = 0 → d.u y = (y,0) ∧
    d.normalField y = inward g h y := by
  have he : ContinuousAt (fun y : E => (y,(0:ℝ))) x := by fun_prop
  filter_upwards [he.eventually d.left,he.eventually d.normal] with y hy hn
  intro hw
  have heq : d.u y = (y,0) := (congrArg d.u hn.start.symm).trans (hy hw)
  exact ⟨heq,by rw [normalField,heq];exact hn.speed⟩

theorem inverse_diff : ∀ᶠ y in 𝓝 x, ∀ v : E,
    partialD (partialD v d.u y) d.c (d.u y) = v ∧
    h (partialD v d.u y).1 = 0 ∧
    fderiv ℝ d.depth y v = (partialD v d.u y).2 ∧
    fderiv ℝ d.foot y v = (partialD v d.u y).1 := by
  filter_upwards [d.limit.eventually d.normal,d.smooth.eventually (by simp),
    eventually_eventually_nhds.mpr d.right] with y hn hu hr
  have he : d.c ∘ d.u =ᶠ[𝓝 y] id := hr.mono fun _ a => a.1
  have hp : (fun z => h (d.u z).1) =ᶠ[𝓝 y] fun _ => 0 := hr.mono fun _ a => a.2
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hi := ((hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp y hd).congr_of_eventuallyEq he.symm
  have hj := (h.hasFDerivAt.comp y hd.fst).congr_of_eventuallyEq hp.symm
  intro v
  refine ⟨DFunLike.congr_fun (hi.unique (hasFDerivAt_id (𝕜:=ℝ) y)) v,
    DFunLike.congr_fun (hj.unique (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y)) v,?_,?_⟩
  · exact DFunLike.congr_fun hd.snd.fderiv v
  · exact DFunLike.congr_fun hd.fst.fderiv v

variable [FiniteDimensional ℝ E]

theorem gradient : ∀ᶠ y in 𝓝 x, fderiv ℝ d.depth y = g y (d.normalField y) ∧
    g y (d.normalField y) (d.normalField y) = 1 := by
  filter_upwards [d.inverse_diff,d.right,d.limit.eventually (gauss d.normal d.hh),
    d.limit.eventually (speed_one d.normal d.hh)] with y hy hr hg hs
  constructor
  · ext v
    have he := hg (partialD v d.u y)
    rw [hr.1,(hy v).1,(hy v).2.1,mul_zero,zero_add] at he
    exact (hy v).2.2.1.trans he.symm
  · unfold pairing at hs
    rw [hr.1] at hs
    exact hs

end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

theorem foot_kill : ∀ᶠ y in 𝓝 x, fderiv ℝ d.foot y (d.normalField y) = 0 := by
  filter_upwards [d.foot_smooth.eventually (by simp),d.limit.eventually d.normal,d.right,
    d.limit.eventually (eventually_eventually_nhds.mpr d.left)] with y hf hn hr he
  have ht : ContinuousAt (fun t : ℝ => ((d.u y).1,t)) (d.u y).2 := by fun_prop
  have hF : (fun t => d.foot (d.c ((d.u y).1,t))) =ᶠ[𝓝 (d.u y).2] fun _ => (d.u y).1 := by
    filter_upwards [ht.eventually he] with t h₁
    rw [foot,h₁ hr.2]
  have hd := time_deriv (hn.smooth.differentiableAt (by norm_num))
  have h₂ := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ hd hr.1.symm
  exact h₂.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hF)

theorem depth_linear {v : E} (hv : h v = 0) :
    fderiv ℝ (fderiv ℝ d.depth) x v v = 0 := by
  let l := fun t : ℝ => x + t • v
  have he : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hl : l 0 = x := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by simpa only [hl] using he.continuousAt.tendsto
  have hf : d.depth ∘ l =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [ht.eventually d.on_wall] with t hw
    have hz : h (l t) = 0 := by simp [l,d.wall,map_add,map_smul,hv]
    exact congrArg Prod.snd (hw hz).1
  have hg : (fun t => fderiv ℝ d.depth (l t) v) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [ht.eventually (d.depth_smooth.eventually (by simp)),
      eventually_eventually_nhds.mpr hf] with t hs hu
    have hp : HasDerivAt l v t := by
      simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hp).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq hu)
  have ha := (d.depth_smooth.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hb := (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).comp_hasDerivAt_of_eq 0 he hl.symm
  simpa using hb.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hg)

end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

def hessian (g : E → Form E) (ρ : E → ℝ) (y v w : E) :=
  fderiv ℝ (fderiv ℝ ρ) y v w - fderiv ℝ ρ y (gamma g y v w)

theorem hessian_symm {ρ : E → ℝ} (hg : MetricAt g y) (hd : ContDiffAt ℝ 2 ρ y)
    (v w : E) : hessian g ρ y v w = hessian g ρ y w v := by
  rw [hessian,hessian,hg.symm,hd.isSymmSndFDerivAt (by simp) v w]

theorem hessian_shift {ρ : E → ℝ} {n : E}
    (he : ∀ u, hessian g ρ y u n = 0) (hs : ∀ u, hessian g ρ y n u = 0)
    (b : ℝ) (v : E) :
    hessian g ρ y (v - b • n) (v - b • n) = hessian g ρ y v v := by
  calc
    _ = hessian g ρ y (v - b • n) v - b * hessian g ρ y (v - b • n) n := by
      simp only [hessian,map_sub,map_smul,smul_eq_mul];ring
    _ = hessian g ρ y v v - b * hessian g ρ y n v := by
      rw [he,mul_zero,sub_zero]
      simp only [hessian,map_sub,map_smul,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul];ring
    _ = _ := by rw [hs,mul_zero,sub_zero]

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem hessian_field : ∀ᶠ y in 𝓝 x, ∀ v w : E,
    hessian g d.depth y v w = g y (nabla g id v d.normalField y) w := by
  filter_upwards [d.metric.eventually,d.field_smooth.eventually (by simp),
    d.depth_smooth.eventually (by simp),eventually_eventually_nhds.mpr d.gradient] with y hm hn hd he
  intro v w
  have hf := (hd.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have ha : (fun z => fderiv ℝ d.depth z w) =ᶠ[𝓝 y] pairing g id d.normalField (fun _ => w) :=
    he.mono fun z hz => DFunLike.congr_fun hz.1 w
  have hb : fderiv ℝ (fderiv ℝ d.depth) y v w =
      partialD v (pairing g id d.normalField (fun _ => w)) y := by
    rw [partialD,← ha.fderiv_eq]
    have h₁ := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv
    simpa using DFunLike.congr_fun h₁.symm v
  have hs : MetricAt g (id y) := hm
  have hi : nabla g id v (fun _ => w) y = gamma g y v w := by
    simp [nabla,partialD]
  rw [hessian,hb,pairing_rule hs differentiableAt_id (hn.differentiableAt le_rfl) (differentiableAt_const w),
    hi,he.self_of_nhds.1]
  exact add_sub_cancel_right _ _

theorem hessian_kill : ∀ᶠ y in 𝓝 x, ∀ v : E, hessian g d.depth y v (d.normalField y) = 0 := by
  filter_upwards [d.metric.eventually,d.field_smooth.eventually (by simp),d.hessian_field,
    eventually_eventually_nhds.mpr d.gradient] with y hm hn hf he
  intro v
  have ha : pairing g id d.normalField d.normalField =ᶠ[𝓝 y] fun _ => 1 :=
    he.mono fun _ h₁ => h₁.2
  have hb : partialD v (pairing g id d.normalField d.normalField) y = 0 := by
    rw [partialD,ha.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  have hs : MetricAt g (id y) := hm
  rw [first_energy hs differentiableAt_id (hn.differentiableAt le_rfl)] at hb
  rw [hf]
  exact (add_self_eq_zero.mp hb)
end Tube

end Fermi
end BoundaryArea.LC
end
end

/-! ## FermiHessian -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 由边界第二基本形式下界得到局部深度 Hessian 的上、下界，并验证深度的符号。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

def ConvexWall (g : E → Form E) (h : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ v, h v = 0 → g x v v ≤ (spanNorm g h x)⁻¹ * h (gamma g x v v)

variable [FiniteDimensional ℝ E]
theorem homogeneous_sign
    {Q P : E → E → ℝ} (hq : ∀ v, ContinuousAt (fun z : E × E => Q z.1 z.2) (x,v))
    (hp : ∀ v, ContinuousAt (fun z : E × E => P z.1 z.2) (x,v))
    (hd : ∀ y v (t : ℝ), Q y (t • v) = t^2 * Q y v)
    (hl : ∀ y v (t : ℝ), P y (t • v) = t * P y v)
    (h₀ : ∀ v, v ≠ 0 → P x v = 0 → 0 < Q x v) :
    ∀ᶠ y in 𝓝 x, ∀ v, P y v = 0 → 0 ≤ Q y v := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0:E) 1, P y v ≠ 0 ∨ 0 < Q y v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro he; simp [he] at hv
    by_cases he : P x v = 0
    · exact ((hq v).eventually (eventually_gt_nhds (h₀ v hn he))).mono fun _ hz => Or.inr hz
    · exact ((hp v).eventually_ne he).mono fun _ hz => Or.inl hz
  filter_upwards [hs] with y hy
  intro v hv
  by_cases he : v = 0
  · have ha := hd y v 0
    simpa [he] using (le_of_eq ha.symm)
  have hn := norm_pos_iff.mpr he
  have ha := hy (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])
  have hb := ha.resolve_left (by rw [hl,hv,mul_zero];simp)
  rw [hd] at hb
  exact (pos_of_mul_pos_right hb (sq_nonneg _)).le

omit [FiniteDimensional ℝ E] in
theorem metric_cont (hg : MetricAt g x) (v : E) :
    ContinuousAt (fun z : E × E => g z.1 z.2 z.2) (x,v) :=
  ((hg.smooth.continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd

theorem hessian_cont {ρ : E → ℝ} (hg : MetricAt g x) (hr : ContDiffAt ℝ 2 ρ x) (v : E) :
    ContinuousAt (fun z : E × E => hessian g ρ z.1 z.2 z.2) (x,v) := by
  have hd := hr.fderiv_right (m:=1) (by norm_num)
  have hh := hd.fderiv_right (m:=0) (by norm_num)
  have h₁ : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ ρ) z.1) (x,v) :=
    hh.continuousAt.comp continuousAt_fst
  have h₂ : ContinuousAt (fun z : E × E => gamma g z.1) (x,v) :=
    hg.regular.continuousAt.tendsto.comp (continuous_fst.tendsto (x,v))
  have h₃ : ContinuousAt (fun z : E × E => fderiv ℝ ρ z.1) (x,v) :=
    hd.continuousAt.comp continuousAt_fst
  exact ((h₁.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
    (h₃.clm_apply ((h₂.clm_apply continuousAt_snd).clm_apply continuousAt_snd))

omit [FiniteDimensional ℝ E] in
theorem hessian_smul {ρ : E → ℝ} (y v : E) (t : ℝ) :
    hessian g ρ y (t • v) (t • v) = t^2 * hessian g ρ y v v := by
  simp only [hessian,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem perpendicular {G : Form E} {n : E} (hg : Positive G) (hn : G n n = 1) (v : E) :
    G n (v - (G n v) • n) = 0 ∧
    G (v - (G n v) • n) (v - (G n v) • n) = G v v - (G n v)^2 ∧
    (G n v)^2 ≤ G v v := by
  have he : G (v - (G n v) • n) (v - (G n v) • n) = G v v - (G n v)^2 := by
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hn,hg.symm v n]
    ring
  refine ⟨by rw [map_sub,map_smul,smul_eq_mul,hn,mul_one,sub_self],he,sub_nonneg.mp ?_⟩
  rw [← he]
  by_cases h : v - G n v • n = 0
  · rw [h,map_zero]
  · exact (hg.pos _ h).le

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem wall_pair : fderiv ℝ d.depth x v = (spanNorm g h x)⁻¹ * h v := by
  rw [d.gradient.self_of_nhds.1,(d.on_wall.self_of_nhds d.wall).2,inward_pair d.metric.pos]

theorem wall_hessian (hb : ConvexWall g h x) (v : E) (hv : fderiv ℝ d.depth x v = 0) :
    hessian g d.depth x v v ≤ -g x v v := by
  rw [d.wall_pair] at hv
  have he := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (span_pos d.metric.pos d.hh).ne')
  rw [hessian,d.depth_linear he,zero_sub,d.wall_pair]
  exact neg_le_neg (hb _ he)

theorem tangent_upper (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, fderiv ℝ d.depth y v = 0 →
      hessian g d.depth y v v ≤ -k * g y v v := by
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ v : E, fderiv ℝ d.depth y v = 0 →
      0 ≤ -k * g y v v - hessian g d.depth y v v := by
    apply homogeneous_sign (Q:=fun y v => -k * g y v v - hessian g d.depth y v v)
      (P:=fun y v => fderiv ℝ d.depth y v)
    · intro v
      exact (continuousAt_const.mul (metric_cont d.metric v)).sub
        (hessian_cont d.metric d.depth_smooth v)
    · intro v
      have h₁ := (d.depth_smooth.fderiv_right (m:=1) (by norm_num)).continuousAt
      have hh : ContinuousAt (fun z : E × E => fderiv ℝ d.depth z.1) (x,v) :=
        h₁.tendsto.comp (continuous_fst.tendsto (x,v))
      exact hh.clm_apply continuousAt_snd
    · intro y v t
      rw [hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    · intro y v t
      rw [map_smul,smul_eq_mul]
    · intro v hn ht
      linarith [d.wall_hessian hb v ht,mul_pos (sub_pos.mpr hk) (d.metric.pos.pos v hn)]
  exact h₁.mono fun _ he v hv => sub_nonneg.mp (he v hv)

theorem upper (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, hessian g d.depth y v v ≤
      -k * (g y v v - (fderiv ℝ d.depth y v)^2) := by
  filter_upwards [d.tangent_upper hb hk,d.gradient,d.hessian_kill,d.metric.eventually,
    d.depth_smooth.eventually (by simp)] with y ht hn hz hg hd
  intro v
  obtain ⟨he,hq,_⟩ := perpendicular hg.pos hn.2 v
  have hu := ht (v - g y (d.normalField y) v • d.normalField y) (by rw [hn.1]; exact he)
  have h₀ (w : E) : hessian g d.depth y (d.normalField y) w = 0 :=
    (hessian_symm hg hd _ _).trans (hz w)
  rw [hessian_shift hz h₀,hq] at hu
  rw [hn.1]
  exact hu
end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem lower : ∃ B > 0, ∀ᶠ y in 𝓝 x, ∀ v, -B * g y v v ≤ hessian g d.depth y v v := by
  let R := fun v => -hessian g d.depth x v v / g x v v
  have hr : ContinuousOn R (sphere (0:E) 1) := by
    intro v hv
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    have h₀ : ContinuousAt (fun w : E => (x,w)) v := by fun_prop
    exact (((hessian_cont d.metric d.depth_smooth v).neg.div (metric_cont d.metric v)
      (d.metric.pos.pos v hn).ne').comp h₀).continuousWithinAt
  obtain ⟨A,hA⟩ := ((isCompact_sphere _ _).image_of_continuousOn hr).bddAbove
  let B := |A| + 1
  have hb : 0 < B := by unfold B;positivity
  refine ⟨B,hb,?_⟩
  have hu : ∀ᶠ y in 𝓝 x, ∀ v : E, (0:ℝ) = 0 → 0 ≤ hessian g d.depth y v v + B * g y v v := by
    apply homogeneous_sign (Q:=fun y v => hessian g d.depth y v v + B * g y v v)
      (P:=fun _ _ => 0)
    · intro v
      exact (hessian_cont d.metric d.depth_smooth v).add (continuousAt_const.mul (metric_cont d.metric v))
    · exact fun _ => continuousAt_const
    · intro y v t
      rw [hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    · intro y v t;exact (mul_zero t).symm
    · intro v hn _
      have hv := norm_pos_iff.mpr hn
      let w := ‖v‖⁻¹ • v
      have hw : w ∈ sphere (0:E) 1 := by
        unfold w
        rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
      have hw' : w ≠ 0 := by intro e; simp [e] at hw
      have ht : R w ≤ A := hA (mem_image_of_mem _ hw)
      have hh : R w < B := by unfold B;linarith [le_abs_self A]
      have hp := (div_lt_iff₀ (d.metric.pos.pos w hw')).mp hh
      have he : 0 < hessian g d.depth x w w + B * g x w w := by linarith
      have heq : ‖v‖ • w = v := smul_inv_smul₀ hv.ne' v
      have hpos := mul_pos (sq_pos_of_pos hv) he
      rw [← heq,hessian_smul]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      linarith only [hpos]
  filter_upwards [hu] with y hy
  intro v
  linarith [hy v rfl]

end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

omit [NormedSpace ℝ E] in
theorem strip {p : E × ℝ → Prop} (hp : ∀ᶠ w in 𝓝 (x,(0:ℝ)), p w) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), ∀ t : ℝ, |t| ≤ |w.2| → p (w.1,t) := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hp
  filter_upwards [ball_mem_nhds (x,(0:ℝ)) hr] with w hw
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hw
  intro t ht
  apply hb
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hw.1,ht.trans_lt hw.2⟩

theorem sign_along {F V : ℝ → ℝ} (he : F 0 = 0)
    (hp : ∀ s, |s| ≤ |t| → HasDerivAt F (V s) s ∧ 0 < V s) :
    (0 ≤ F t ↔ 0 ≤ t) ∧ (F t = 0 ↔ t = 0) := by
  have ha (a b : ℝ) (ha : -|t| ≤ a) (hb : b ≤ |t|) (hab : a < b) : F a < F b := by
    have hd (s : ℝ) (hs : s ∈ Icc a b) := hp s (abs_le.mpr ⟨ha.trans hs.1,hs.2.trans hb⟩)
    obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope F V hab
      (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (Ioo_subset_Icc_self hu)).1)
    have hv := (hd s (Ioo_subset_Icc_self hs)).2
    rw [heq] at hv
    rw [lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hv
    exact sub_pos.mp hv
  rcases lt_trichotomy t 0 with hn|hn|hn
  · have h₁ := ha t 0 (neg_abs_le t) (abs_nonneg t) hn
    rw [he] at h₁
    simp [hn.not_ge,h₁.not_ge,hn.ne,h₁.ne]
  · simp [hn,he]
  · have h₁ := ha 0 t (neg_nonpos.mpr (abs_nonneg _)) (le_abs_self _) hn
    rw [he] at h₁
    simp [hn.le,h₁.le,hn.ne',h₁.ne']

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem sign : ∀ᶠ y in 𝓝 x, (0 ≤ h y ↔ 0 ≤ d.depth y) ∧ (h y = 0 ↔ d.depth y = 0) := by
  have ht : ContinuousAt (fun w => h (partialD τ d.c w)) (x,(0:ℝ)) :=
    h.continuous.continuousAt.comp (partialD_smooth τ d.normal.self_of_nhds.smooth).continuousAt
  have hp : 0 < h (partialD τ d.c (x,0)) := by
    have hi : partialD τ d.c (x,0) = inward g h x := d.normal.self_of_nhds.speed
    rw [hi,inward_height d.metric.pos d.hh]
    exact span_pos d.metric.pos d.hh
  filter_upwards [d.right,d.limit.eventually (strip (d.normal.and
    (ht.eventually (eventually_gt_nhds hp))))] with y hy hw
  let F := fun t => h (d.c ((d.u y).1,t))
  let V := fun t => h (partialD τ d.c ((d.u y).1,t))
  have hs : d.c ((d.u y).1,0) = (d.u y).1 := (hw (d.u y).2 le_rfl).1.start
  have h₀ : F 0 = 0 := by unfold F; rw [hs,hy.2]
  have ha : h y = F (d.u y).2 := congrArg h hy.1.symm
  rw [ha]
  apply sign_along (V:=V) h₀
  intro t ht'
  obtain ⟨hn,hv⟩ := hw t ht'
  exact ⟨h.hasFDerivAt.comp_hasDerivAt _ (time_deriv (hn.smooth.differentiableAt (by norm_num))),hv⟩
end Tube

end Fermi
end BoundaryArea.LC
end
end

/-! ## FermiExpansion -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 沿法向流的切向收缩率与垂足映射的扩张率。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

theorem path_limit : Tendsto d.c (𝓝 (x,(0:ℝ))) (𝓝 x) := by
  have he : d.c (x,0) = x := d.normal.self_of_nhds.start
  simpa only [he] using d.normal.self_of_nhds.smooth.continuousAt.tendsto

theorem field_change : ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → ∀ i : E × ℝ, h i.1 = 0 →
    nabla g d.c i (partialD τ d.c) w =
      nabla g id (partialD i d.c w) d.normalField (d.c w) := by
  filter_upwards [eventually_eventually_nhds.mpr d.left,d.normal,
    d.path_limit.eventually (d.field_smooth.eventually (by simp))] with w hl hn hm
  intro hw i hi
  let l := fun t : ℝ => w + t • i
  have he : HasDerivAt l i 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const i).const_add w
  have h₀ : l 0 = w := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 w) := by simpa only [h₀] using he.continuousAt.tendsto
  have hu : (fun t => d.normalField (d.c (l t))) =ᶠ[𝓝 0] (fun t => partialD τ d.c (l t)) := by
    filter_upwards [ht.eventually hl] with t ha
    have hb : h (l t).1 = 0 := by simp [l,map_add,map_smul,hw,hi]
    rw [normalField,ha hb]
  have hd := (hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he h₀.symm
  have hj := ((partialD_smooth τ hn.smooth).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 he h₀.symm
  have hf := (hm.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (congrArg d.c h₀.symm)
  have hdiff : partialD i (partialD τ d.c) w =
      partialD (partialD i d.c w) d.normalField (d.c w) :=
    hj.unique (hf.congr_of_eventuallyEq hu.symm)
  have hn' : d.normalField (d.c w) = partialD τ d.c w := by
    rw [normalField,hl.self_of_nhds hw]
  rw [nabla,nabla,hdiff,hn']
  simp [partialD]

def energy (v : E) := pairing g d.c (partialD (v,(0:ℝ)) d.c) (partialD (v,(0:ℝ)) d.c)

variable [FiniteDimensional ℝ E]

theorem energy_diff (hb : ConvexWall g h x) {k : ℝ} (hk : k < 1) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → ∀ v : E, h v = 0 →
      0 ≤ d.energy v w ∧ ∃ a, HasDerivAt (fun t => d.energy v (w.1,t)) a w.2 ∧
        a ≤ -2*k*d.energy v w := by
  filter_upwards [d.normal,d.path_limit.eventually d.hessian_field,
    d.path_limit.eventually (d.tangent_upper hb hk),d.field_change,
    d.path_limit.eventually d.gradient,gauss d.normal d.hh,d.left] with w hn hh ht hf hg ha hl
  intro hw v hv
  let i := (v,(0:ℝ))
  let V := partialD i d.c
  have hp : 0 ≤ g (d.c w) (V w) (V w) := by
    by_cases he : V w = 0
    · rw [he,map_zero]
    · exact (hn.metric.pos.pos _ he).le
  have hd := hn.smooth.differentiableAt (by norm_num)
  have hV := (partialD_smooth i hn.smooth).differentiableAt le_rfl
  refine ⟨hp,_,time_deriv (pairing_diff hn.metric hd hV hV),?_⟩
  have hi : fderiv ℝ d.depth (d.c w) (V w) = 0 := by
    rw [hg.1,normalField,hl hw,ha]
    simp [i,hv]
  unfold energy
  rw [first_energy hn.metric hd hV,exchange hn.metric hn.smooth τ i,hf hw i hv,← hh]
  change hessian g d.depth (d.c w) (V w) (V w) + hessian g d.depth (d.c w) (V w) (V w) ≤
    -2*k*g (d.c w) (V w) (V w)
  linarith only [ht _ hi]

end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem shrinking {F : ℝ → ℝ} {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hd : ∀ t ∈ Icc 0 r, 0 ≤ F t ∧ ∃ a, HasDerivAt F a t ∧ a ≤ -2*k*F t) :
    (1+k*r)^2 * F r ≤ F 0 := by
  rcases hr.eq_or_lt with e|hr
  · simp [← e]
  let H := fun t => (1+k*t)^2 * F t
  have hh (t) (ht : t ∈ Icc 0 r) : HasDerivAt H (deriv H t) t ∧ deriv H t ≤ 0 := by
    obtain ⟨hf,a,ha,hb⟩ := hd t ht
    have hg : HasDerivAt (fun s => 1+k*s) k t := by
      simpa using ((hasDerivAt_id' t).const_mul k).const_add (1:ℝ)
    have he := (hg.pow 2).mul ha
    have ht₀ := ht.1
    refine ⟨he.differentiableAt.hasDerivAt,?_⟩
    change deriv ((fun s => 1+k*s)^2 * F) t ≤ 0
    rw [he.deriv]
    norm_num [Pi.pow_apply]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (1+k*t)),
      show 0 ≤ 2*k^2*t*(1+k*t)*F t by positivity]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope H (deriv H) hr
    (fun s hs => (hh s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hh s (Ioo_subset_Icc_self hs)).1)
  have hu := (hh t (Ioo_subset_Icc_self ht)).2
  rw [he,sub_zero,div_le_iff₀ hr,zero_mul] at hu
  simpa [H] using (sub_nonpos.mp hu)

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem contraction (hb : ConvexWall g h x) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 (x,(0:ℝ)), h w.1 = 0 → 0 ≤ w.2 → ∀ v : E, h v = 0 →
      (1+k*w.2)^2 * d.energy v w ≤ g w.1 v v := by
  have he : ContinuousAt (fun w : E × ℝ => (w.1,(0:ℝ))) (x,0) := by fun_prop
  filter_upwards [strip (d.energy_diff hb hk.2),he.eventually (eventually_eventually_nhds.mpr d.normal)]
    with w hw hn
  intro hx hr v hv
  have h₀ : d.energy v (w.1,0) = g w.1 v v := by
    have hs : d.c (w.1,0) = w.1 := hn.self_of_nhds.start
    have hh : partialD (v,(0:ℝ)) d.c (w.1,0) = v := by rw [start_diff hn];simp
    rw [energy,pairing,hs,hh]
  rw [← h₀]
  apply shrinking (F:=fun t => d.energy v (w.1,t)) hr hk.1.le
  intro t ht
  exact hw t (by rw [abs_of_nonneg ht.1,abs_of_nonneg hr];exact ht.2) hx v hv

theorem expansion (hb : ConvexWall g h x) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, 0 ≤ d.depth y → ∀ v : E, fderiv ℝ d.depth y v = 0 →
      (1+k*d.depth y)^2 * g y v v ≤
        g (d.foot y) (fderiv ℝ d.foot y v) (fderiv ℝ d.foot y v) := by
  filter_upwards [d.limit.eventually (d.contraction hb hk),d.right,d.inverse_diff] with y hy he hd
  intro hr v hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd v
  have hi : ((partialD v d.u y).1,(0:ℝ)) = partialD v d.u y :=
    Prod.ext rfl (hv.symm.trans h₃)
  have hw := hy he.2 hr _ h₂
  rw [energy,pairing,hi,h₁,he.1] at hw
  rw [h₄]
  exact hw

end Tube

end Fermi
end BoundaryArea.LC
end
end

/-! ## DepthDistance -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 边界形算子与坐标 Hessian 一致。沿最短路比较深度与路长并处理等号。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem segment_compare {L : ℝ} {F : ℝ → ℝ} {P : ℝ → E} (hl : 0 < L) (h₀ : F 0 = 0)
    (hf : ContinuousOn F (Icc 0 L)) (hp : ContinuousOn P (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, ∃ a, HasDerivAt F a t ∧ a ≤ 1 ∧ (a = 1 → HasDerivAt P 0 t)) :
    F L ≤ L ∧ (F L = L → P L = P 0) := by
  let J := fun t => F t - t
  have hj (t) (ht : t ∈ Ioo 0 L) : DifferentiableAt ℝ J t ∧ deriv J t ≤ 0 := by
    obtain ⟨a,ha,hb,_⟩ := hd t ht
    have hh : HasDerivAt J (a-1) t := ha.sub (hasDerivAt_id' t)
    exact ⟨hh.differentiableAt,hh.deriv.trans_le (sub_nonpos.mpr hb)⟩
  have hm : AntitoneOn J (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.sub continuousOn_id)
    · rw [interior_Icc];exact fun t ht => (hj t ht).1.differentiableWithinAt
    · rw [interior_Icc];exact fun t ht => (hj t ht).2
  have ha := left_mem_Icc.mpr hl.le
  have hb := right_mem_Icc.mpr hl.le
  have h₁ := hm ha hb hl.le
  refine ⟨by simpa [J,h₀] using h₁,?_⟩
  intro he
  have hh : EqOn F id (Icc 0 L) := by
    intro t ht
    have hl' := hm ha ht ht.1
    have hr' := hm ht hb ht.2
    unfold J at hl' hr'
    change F t = t
    linarith
  have hd' (t) (ht : t ∈ Ioo 0 L) : HasDerivAt P 0 t := by
    obtain ⟨a,ha,_,hv⟩ := hd t ht
    exact hv (ha.unique ((hasDerivAt_id t).congr_of_eventuallyEq
      (hh.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))))
  have hu (t) (ht : t ∈ Icc 0 L) : P t = P (L/2) := by
    have hm' : t ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne];exact ht
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hm'
    refine tendsto_nhds_unique_of_eventuallyEq ((hp t ht).mono Ioo_subset_Icc_self)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd' u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd' u hu).deriv) hs ⟨half_pos hl,half_lt_self hl⟩
  exact (hu L hb).trans (hu 0 ha).symm

namespace Tube
variable (d : Tube g h x)
local notation "τ" => timeDir E

variable [FiniteDimensional ℝ E]

theorem unit_compare : ∀ᶠ y in 𝓝 x, ∀ v, g y v v = 1 →
    fderiv ℝ d.depth y v ≤ 1 ∧
    (fderiv ℝ d.depth y v = 1 → fderiv ℝ d.foot y v = 0) := by
  filter_upwards [d.gradient,d.foot_kill,d.metric.eventually] with y hn hh hg
  intro v hv
  obtain ⟨_,he,hq⟩ := perpendicular hg.pos hn.2 v
  rw [hv] at he hq
  rw [hn.1]
  refine ⟨by nlinarith,?_⟩
  intro ha
  rw [ha,one_smul,one_pow,sub_self] at he
  by_cases h : v = d.normalField y
  · rwa [h]
  · exact ((hg.pos.pos _ (sub_ne_zero.mpr h)).ne' he).elim
end Tube

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU1 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

variable {p : (I6).boundary M} {g : Space 6 → Form (Space 6)}
local notation "x₀" => extChartAt I6 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem span_raw (he : EqOn g (metricIn I6 (p:M)) (range I6)) :
    spanNorm g height6.h x₀ = ‖height6.raw (p:M)‖ := by
  have hm := he (show x₀ ∈ range I6 from mem_range_self _)
  have hu : up g height6.h x₀ = -coframe I6 (p:M) (height6.raw (p:M)) := by
    unfold up
    rw [hm,Height.raw,ContinuousLinearEquiv.apply_symm_apply,map_neg,neg_neg]
  have hs := height6.raw_inner (p:M) (height6.raw (p:M))
  rw [real_inner_self_eq_norm_sq] at hs
  rw [spanNorm,hu,map_neg,← hs,Real.sqrt_sq (norm_nonneg _)]

theorem convex_wall6 (hc : (height6.boundaryForm M).lower 1)
    (he : EqOn g (metricIn I6 (p:M)) (range I6)) (hg : MetricAt g x₀) :
    ConvexWall g height6.h x₀ := by
  intro v hv
  let w := (coframe I6 (p:M)).symm v
  have heq : coframe I6 (p:M) w = v := (coframe I6 (p:M)).apply_symm_apply v
  let u : PlaneAt p (height6.normal (p:M)) :=
    ⟨w,(height6.tangent_iff p w).mpr (by rw [heq,hv])⟩
  have hh : 1 * ‖u‖ ^ 2 ≤ height6.shape p u u := hc p u
  rw [one_mul,Height.shape_eq,gamma_extension (x:=x₀) he (I6).uniqueDiffOn
    (mem_range_self _) hg] at hh
  have hu : coframe I6 (p:M) u = v := heq
  rw [hu] at hh
  have h₁ : g x₀ v v = ‖u‖^2 := by
    rw [he (show x₀ ∈ range I6 from mem_range_self _),← hu,metric_center,real_inner_self_eq_norm_sq]
    rfl
  rw [span_raw he,h₁]
  exact hh

structure WallTube (p : (I6).boundary M) where
  g : Space 6 → Form (Space 6)
  ext : EqOn g (metricIn I6 (p:M)) (range I6)
  d : Tube g height6.h (extChartAt I6 (p:M) (p:M))
  curv : ConvexWall g height6.h (extChartAt I6 (p:M) (p:M))

theorem wall_tube (hc : (height6.boundaryForm M).lower 1) (p : (I6).boundary M) :
    Nonempty (WallTube p) := by
  haveI : IsContMDiffRiemannianBundle I6 (↑(3:ℕ)) (Space 6)
      (fun y : M => TangentSpace I6 y) := by norm_num; infer_instance
  obtain ⟨G,he,hd,hg⟩ := chart_extension (k:=3) (by decide) p
  have hd' : ContDiffAt ℝ 3 G (extChartAt I6 (p:M) (p:M)) := by simpa using hd
  obtain ⟨d⟩ := tube hg hd' height6.nonzero (height6.zero_height p)
  exact ⟨⟨G,he,d,convex_wall6 hc he hg⟩⟩

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU2 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

def r (y : M) := b.d.depth (φ y)
def z (y : M) := b.d.foot (φ y)
def base (y : M) := (φ).symm (b.z y)

structure Good (y : M) : Prop where
  src : y ∈ (φ).source
  depth : ContDiffAt ℝ 2 b.d.depth (φ y)
  foot : ContDiffAt ℝ 2 b.d.foot (φ y)
  wall : y ∈ (I6).boundary M → b.r y = 0 ∧ b.z y = φ y
  compare : ∀ v, b.g (φ y) v v = 1 → fderiv ℝ b.d.depth (φ y) v ≤ 1 ∧
    (fderiv ℝ b.d.depth (φ y) v = 1 → fderiv ℝ b.d.foot (φ y) v = 0)

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem good : ∀ᶠ y in 𝓝 (p:M), b.Good y := by
  have ht : ContinuousAt φ (p:M) := continuousAt_extChartAt (I:=I6) (p:M)
  filter_upwards [extChartAt_source_mem_nhds (I:=I6) (p:M),
    ht.eventually (b.d.depth_smooth.eventually (by simp)),
    ht.eventually (b.d.foot_smooth.eventually (by simp)),
    ht.eventually b.d.on_wall,ht.eventually b.d.unit_compare] with y hy hd hf hw hu
  refine ⟨hy,hd,hf,?_,hu⟩
  intro he
  have hh : height6.h (φ y) = 0 := (wall_chart hy).mp he
  exact ⟨congrArg Prod.snd (hw hh).1,congrArg Prod.fst (hw hh).1⟩

variable [IsRiemannianManifold I6 M]

theorem shortest (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I6).interior M))
    (hw : γ 0 ∈ (I6).boundary M) (hm : ∀ t ∈ Icc 0 L, b.Good (γ t)) :
    b.r (γ L) ≤ L ∧ (b.r (γ L) = L → b.z (γ L) = φ (γ 0)) := by
  have hs := (hm 0 (left_mem_Icc.mpr hl.le)).wall hw
  have ht : ContinuousOn (φ ∘ γ) (Icc 0 L) :=
    (continuousOn_extChartAt (I:=I6) (p:M)).comp hu.cont (fun t h => (hm t h).src)
  rw [← hs.2]
  apply segment_compare (F:=b.r ∘ γ) (P:=b.z ∘ γ) hl hs.1
  · exact fun t h => (hm t h).depth.continuousAt.tendsto.comp (ht t h)
  · exact fun t h => (hm t h).foot.continuousAt.tendsto.comp (ht t h)
  intro t h
  have hn := hm t (Ioo_subset_Icc_self h)
  have ha := segment_geodesic hu h hi
  have hv := chart_velocity ha.2.1 hn.src
  dsimp only at hv
  rw [ha.2.2.1] at hv
  have he : b.g (φ (γ t)) (deriv (φ ∘ γ) t) (deriv (φ ∘ γ) t) = 1 := by
    rw [b.ext (show φ (γ t) ∈ range I6 from mem_range_self _)]
    exact hv
  have hd : DifferentiableAt ℝ (φ ∘ γ) t := by
    have hh := (mdifferentiableAt_extChartAt (I:=I6) (x:=(p:M))
      (show γ t ∈ (chartAt _ (p:M)).source by rw [← extChartAt_source I6];exact hn.src)).comp t ha.2.1
    exact mdifferentiableAt_iff_differentiableAt.mp hh
  obtain ⟨h₁,h₂⟩ := hn.compare _ he
  have hdep := (hn.depth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine ⟨_,hdep,h₁,?_⟩
  intro he'
  have hf := (hn.foot.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [h₂ he'] at hf
  exact hf

end WallTube

end BoundaryArea.Six
end
end

/-! ## DepthFoot -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 法向路径的长度估计、最近点唯一性、跨图识别及等深截面上垂足映射的单射性。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU3 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem segment_control : ∀ᶠ w in 𝓝 (x₀,(0:ℝ)), height6.h w.1 = 0 → 0 ≤ w.2 →
    ∀ t ∈ Icc (0:ℝ) 1,
      let z := (w.1,t*w.2)
      b.d.c z ∈ (φ).target ∧ ContDiffAt ℝ 2 b.d.c z ∧
      metricIn I6 (p:M) (b.d.c z) (partialD (Fermi.timeDir (Space 6)) b.d.c z)
        (partialD (Fermi.timeDir (Space 6)) b.d.c z) = 1 := by
  have ht : ∀ᶠ y in 𝓝 x₀, y ∈ range I6 → y ∈ (φ).target :=
    eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr
      (extChartAt_target_mem_nhdsWithin (I:=I6) (p:M)))
  have hs := strip (b.d.normal.and (b.d.left.and ((speed_one b.d.normal b.d.hh).and
    (b.d.path_limit.eventually (ht.and b.d.sign)))))
  filter_upwards [hs] with w hw
  intro hh hr t h
  obtain ⟨hn,hl,hg,ha,hb⟩ := hw (t*w.2) (by
    rw [abs_of_nonneg (mul_nonneg h.1 hr),abs_of_nonneg hr]
    exact mul_le_of_le_one_left hr h.2)
  have hj : b.d.c (w.1,t*w.2) ∈ range I6 := by
    rw [height6.model]
    apply hb.1.mpr
    rw [Tube.depth,hl hh]
    exact mul_nonneg h.1 hr
  refine ⟨ha hj,hn.smooth,?_⟩
  rw [← b.ext hj]
  exact hg

variable [IsRiemannianManifold I6 M]

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem short_path : ∀ᶠ w in 𝓝 (x₀,(0:ℝ)), height6.h w.1 = 0 → 0 ≤ w.2 →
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
      have hl : HasDerivAt l (w.2 • Fermi.timeDir (Space 6)) t := by
        simpa [l,Fermi.timeDir] using (hasDerivAt_const t w.1).prodMk ((hasDerivAt_id' t).mul_const w.2)
      obtain ⟨_,hs,he⟩ := hw hh hr t (Ioo_subset_Icc_self h)
      have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl
      change metricIn I6 (p:M) (b.d.c (l t)) (deriv (b.d.c ∘ l) t) (deriv (b.d.c ∘ l) t) ≤ _
      rw [hd.deriv,map_smul,map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold partialD at he
      simp only [l,he,mul_one,sq,le_refl]
    · intro t h
      exact (((hw hh hr t h).2.1.comp t (f:=l) (hc t)).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffWithinAt
  rwa [h₀,h₁] at ht

end WallTube

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU4 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem continuous_depth : ContinuousAt b.r (p:M) :=
  b.d.depth_smooth.continuousAt.tendsto.comp (continuousAt_extChartAt (I:=I6) (p:M)).tendsto

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem center_zero : b.r (p:M) = 0 := b.d.depth_center

variable [IsRiemannianManifold I6 M]

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem path : ∀ᶠ y in 𝓝 (p:M),
    b.base y ∈ (I6).boundary M ∧ φ (b.base y) = b.z y ∧ dist (b.base y) y ≤ b.r y := by
  have ht := continuousAt_extChartAt (I:=I6) (p:M)
  filter_upwards [ht.eventually b.d.sign,ht.eventually b.d.right,ht.eventually
    (b.d.limit.eventually b.short_path),extChartAt_source_mem_nhds (I:=I6) (p:M)] with y hs hr hw hy
  have hh : φ y ∈ range I6 := mem_range_self _
  rw [height6.model] at hh
  obtain ⟨ha,hb⟩ := hw hr.2 (hs.1.mp hh)
  have ht' : b.z y ∈ (φ).target := ha
  have he : φ (b.base y) = b.z y := (φ).right_inv ht'
  rw [hr.1,(φ).left_inv hy] at hb
  refine ⟨?_,he,hb⟩
  apply (wall_chart ((φ).map_target ht')).mpr
  change height6.h (φ (b.base y)) = 0
  rw [he]
  exact hr.2

variable [CompactSpace M]

theorem nearest_test (hc : (height6.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), ∀ q ∈ (I6).boundary M, dist q y ≤ b.r y →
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

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU5 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

open Classical in
def footM (y : M) : M :=
  if h : ∃ q ∈ (I6).boundary M, ∀ z ∈ (I6).boundary M, dist q y ≤ dist z y
  then h.choose else y

def depthM (y : M) := dist (footM y) y

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

variable [IsRiemannianManifold I6 M] [CompactSpace M]

theorem identify (hc : (height6.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), footM y = b.base y ∧ footM y ∈ (I6).boundary M ∧
      φ (footM y) = b.z y ∧ depthM y = b.r y := by
  filter_upwards [b.path,b.nearest_test hc] with y hp hn
  have he : ∃ q ∈ (I6).boundary M, ∀ z ∈ (I6).boundary M, dist q y ≤ dist z y := by
    refine ⟨b.base y,hp.1,fun z hz => ?_⟩
    rcases le_total (dist z y) (b.r y) with h|h
    · rw [(hn z hz h).2]
    · exact hp.2.2.trans h
  have ha := he.choose_spec
  have hh := hn he.choose ha.1 ((ha.2 _ hp.1).trans hp.2.2)
  have hf : footM y = he.choose := by unfold footM;rw [dif_pos he]
  rw [depthM,hf,hh.2]
  exact ⟨rfl,hp.1,hp.2.1,(hn _ hp.1 hp.2.2).1⟩

theorem recover (hc : (height6.boundaryForm M).lower 1) :
    ∀ᶠ y in 𝓝 (p:M), (φ).symm (b.d.c (φ (footM y),depthM y)) = y := by
  filter_upwards [b.identify hc,(continuousAt_extChartAt (I:=I6) (p:M)).eventually b.d.right,
    b.good] with y he hr hg
  rw [he.2.2.1,he.2.2.2]
  exact (congrArg (φ).symm hr.1).trans ((φ).left_inv hg.src)
end WallTube

omit [RiemannianBundle (fun y : M => TangentSpace I6 y)]
  [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem uniform_collar [CompactSpace M] {ι : Type*} {P : ι → M → Prop}
    (h : ∀ q : (I6).boundary M, ∃ i, ∀ᶠ y in 𝓝 (q:M), P i y) :
    ∃ δ > 0, ∀ q ∈ (I6).boundary M, ∃ i, ∀ y ∈ ball q δ, P i y := by
  have hc : IsCompact ((I6).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (open_inside I6 M).isClosed_compl.isCompact
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ (I6).boundary M, ∃ i, ∀ y ∈ ball q r, P i y := by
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

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU6 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

variable [IsRiemannianManifold I6 M] [CompactSpace M]

theorem collar_injective (hc : (height6.boundaryForm M).lower 1) :
    ∃ δ > 0, ∀ y z : M, footM y ∈ (I6).boundary M → depthM y < δ →
      footM y = footM z → depthM y = depthM z → y = z := by
  let P := fun (i : M × ℝ → M) (y : M) => i (footM y,depthM y) = y
  have h (p : (I6).boundary M) : ∃ i, ∀ᶠ y in 𝓝 (p:M), P i y := by
    obtain ⟨b⟩ := wall_tube hc p
    let φ := extChartAt I6 (p:M)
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

end BoundaryArea.Six
end
end

/-! ## DepthUniform -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 由紧致性得到统一法向估计。沿最短弦求有符号深度的一、二阶单侧导数。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU7 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

variable [IsRiemannianManifold I6 M] [CompactSpace M]

structure Patch (B k : ℝ) (y : M) : Prop where
  src : y ∈ (φ).source
  foot_src : footM y ∈ (φ).source
  foot_wall : footM y ∈ (I6).boundary M
  metric : MetricAt b.g (φ y)
  grad : fderiv ℝ b.d.depth (φ y) = b.g (φ y) (b.d.normalField (φ y))
  unit : b.g (φ y) (b.d.normalField (φ y)) (b.d.normalField (φ y)) = 1
  smooth : ContDiffAt ℝ 2 b.d.depth (φ y)
  smoothFoot : ContDiffAt ℝ 2 b.d.foot (φ y)
  depth : depthM =ᶠ[𝓝 y] b.r
  foot : (fun x => φ (footM x)) =ᶠ[𝓝 y] b.z
  lower : ∀ v, -B * b.g (φ y) v v ≤ hessian b.g b.d.depth (φ y) v v
  upper : ∀ v, hessian b.g b.d.depth (φ y) v v ≤
    -k * (b.g (φ y) v v - (fderiv ℝ b.d.depth (φ y) v)^2)
  expand : ∀ v, fderiv ℝ b.d.depth (φ y) v = 0 →
    (1+k*depthM y)^2 * b.g (φ y) v v ≤
    b.g (φ (footM y)) (fderiv ℝ b.d.foot (φ y) v) (fderiv ℝ b.d.foot (φ y) v)

theorem patches (hc : (height6.boundaryForm M).lower 1) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ B > 0, ∀ᶠ y in 𝓝 (p:M), b.Patch B k y := by
  obtain ⟨B,hB,hl⟩ := b.d.lower
  have ht := continuousAt_extChartAt (I:=I6) (p:M)
  have hs : ∀ᶠ y in 𝓝 (p:M), footM y ∈ (φ).source := by
    have hj : Tendsto b.z (𝓝 (p:M)) (𝓝 x₀) := by
      have hf := b.d.foot_smooth.continuousAt.tendsto.comp ht.tendsto
      rwa [b.d.foot_center] at hf
    have htar : ∀ᶠ z in 𝓝 x₀, z ∈ range I6 → z ∈ (φ).target :=
      eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (extChartAt_target_mem_nhdsWithin (p:M)))
    filter_upwards [b.identify hc,hj.eventually htar] with y hy ha
    have hz : b.z y ∈ range I6 := hy.2.2.1 ▸ (show φ (footM y) ∈ range I6 from mem_range_self _)
    rw [hy.1]
    exact (φ).map_target (ha hz)
  refine ⟨B,hB,?_⟩
  filter_upwards [b.good,hs,ht.eventually b.d.metric.eventually,ht.eventually b.d.gradient,
    ht.eventually hl,ht.eventually (b.d.upper b.curv hk.2),ht.eventually (b.d.expansion b.curv hk),
    eventually_eventually_nhds.mpr (b.identify hc)] with y hy hf hm hg h₁ h₂ h₃ he
  have hu := he.self_of_nhds
  refine ⟨hy.src,hf,hu.2.1,hm,hg.1,hg.2,hy.depth,hy.foot,he.mono fun _ h => h.2.2.2,
    he.mono fun _ h => h.2.2.1,h₁,h₂,?_⟩
  rw [hu.2.2.1,hu.2.2.2]
  exact h₃ ((show 0 ≤ depthM y from dist_nonneg).trans_eq hu.2.2.2)

end WallTube

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU8 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

omit [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)] in
theorem Patch.enlarge {y : M} {B B' k : ℝ} {b : WallTube p}
    (hp : b.Patch B k y) (he : B ≤ B') : b.Patch B' k y := by
  refine { hp with lower := ?_ }
  intro v
  have hn : 0 ≤ b.g (φ y) v v := by
    by_cases h : v = 0
    · rw [h,map_zero]
    · exact (hp.metric.pos.pos _ h).le
  exact (mul_le_mul_of_nonneg_right (neg_le_neg he) hn).trans (hp.lower v)
end WallTube

open WallTube

variable [IsRiemannianManifold I6 M] [CompactSpace M]

theorem patch_radius (hc : (height6.boundaryForm M).lower 1) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ B > 0, ∃ δ > 0, ∀ q ∈ (I6).boundary M, ∃ p : (I6).boundary M, ∃ b : WallTube p,
      ∀ y ∈ ball q δ, b.Patch B k y := by
  have ht : IsCompact ((I6).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (open_inside I6 M).isClosed_compl.isCompact
  let P := fun (B : ℝ) (q : M) => ∃ p : (I6).boundary M, ∃ b : WallTube p,
    ∀ᶠ y in 𝓝 q, b.Patch B k y
  have hs : ∀ᶠ B in atTop, ∀ q ∈ (I6).boundary M, P B q := by
    have help : {z : ℝ × M | P z.1 z.2} ∈ (atTop : Filter ℝ) ×ˢ (𝓝ˢ ((I6).boundary M)) := by
      apply ht.mem_prod_nhdsSet_of_forall
      intro q hq
      let p : (I6).boundary M := ⟨q,hq⟩
      obtain ⟨b⟩ := wall_tube hc p
      obtain ⟨B,_,hb⟩ := b.patches hc hk
      filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop B)
        (eventually_eventually_nhds.mpr hb)] with z hz
      exact ⟨p,b,hz.2.mono fun _ h => h.enlarge hz.1⟩
    have hu : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ (𝓝ˢ ((I6).boundary M)), P z.1 z.2 := help
    exact hu.curry.mono fun _ h => h.self_of_nhdsSet
  obtain ⟨B,hB,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and hs).exists
  let Q := fun (a : Σ p : (I6).boundary M, WallTube p) (y : M) => a.2.Patch B k y
  have hu (q : (I6).boundary M) : ∃ a, ∀ᶠ y in 𝓝 (q:M), Q a y := by
    obtain ⟨p,b,h⟩ := ha q q.property
    exact ⟨⟨p,b⟩,h⟩
  obtain ⟨δ,hδ,hh⟩ := uniform_collar hu
  refine ⟨B,hB,δ,hδ,?_⟩
  intro q hq
  obtain ⟨⟨p,b⟩,he⟩ := hh q hq
  exact ⟨p,b,he⟩

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC
namespace Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x y v : E} {h : E →L[ℝ] ℝ} {a t : ℝ}

theorem rate_formula {S : Set ℝ} {z V : ℝ → E} {ρ : E → ℝ}
    (hs : ContDiffAt ℝ 2 ρ (z t))
    (hz : HasDerivWithinAt z (V t) S t)
    (hv : HasDerivWithinAt V (-gamma g (z t) (V t) (V t)) S t) :
    HasDerivWithinAt (ρ ∘ z) (fderiv ℝ ρ (z t) (V t)) S t ∧
    HasDerivWithinAt (fun s => fderiv ℝ ρ (z s) (V s))
      (hessian g ρ (z t) (V t) (V t)) S t := by
  have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hh := ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivWithinAt t hz
  refine ⟨hd,?_⟩
  simpa only [Function.comp_apply,map_neg,sub_eq_add_neg,hessian,add_comm] using hh.clm_apply hv

end Fermi
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU10 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

variable [IsRiemannianManifold I6 M] {B k : ℝ}
local notation "I₀" => Icc (0:ℝ) L
local notation "V₀" => alongChart I6 γ (p:M) (curveVelocity I6 γ (Icc 0 L))

theorem coordinates (hc : (height6.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I6).interior M))
    (ht : t ∈ I₀) (hp : γ t ∈ (φ).source) :
    HasDerivWithinAt (φ ∘ γ) (V₀ t) I₀ t ∧ b.g (φ (γ t)) (V₀ t) (V₀ t) = 1 := by
  have hd := (segment_model hc hl hu hi ht).derivative ht
  have hs := uniqueDiffOn_Icc hl t ht
  have h₁ : V₀ t = derivWithin (φ ∘ γ) I₀ t :=
    velocity_components hp (hu.cont t ht) hs hd
  have h₂ := curve_change (mem_extChartAt_source (γ t)) hp (hu.cont t ht) hd.hasDerivWithinAt
  refine ⟨by rw [h₁]; exact h₂.differentiableWithinAt.hasDerivWithinAt,?_⟩
  rw [b.ext (show φ (γ t) ∈ range I6 from mem_range_self _),← along_inner hp,
    real_inner_self_eq_norm_sq,(segment_velocity hc hl hu hi).2.1 t ht,one_pow]

theorem coords_rate (hc : (height6.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I6).interior M))
    (ht : t ∈ I₀) (hp : b.Patch B k (γ t)) :
    HasDerivWithinAt (depthM ∘ γ) (fderiv ℝ b.d.depth (φ (γ t)) (V₀ t)) I₀ t ∧
    HasDerivWithinAt (fun s => fderiv ℝ b.d.depth (φ (γ s)) (V₀ s))
      (hessian b.g b.d.depth (φ (γ t)) (V₀ t) (V₀ t)) I₀ t := by
  have hd := (b.coordinates hc hl hu hi ht hp.src).1
  have he := (segment_velocity hc hl hu hi).1 t ht _ hp.src
  rw [hd.derivWithin (uniqueDiffOn_Icc hl t ht),
    gamma_extension b.ext (I6).uniqueDiffOn (show φ (γ t) ∈ range I6 from mem_range_self _) hp.metric] at he
  obtain ⟨ha,hb⟩ := rate_formula hp.smooth hd he
  exact ⟨ha.congr_of_eventuallyEq ((hu.cont t ht).eventually hp.depth) hp.depth.eq_of_nhds,hb⟩

end WallTube

end BoundaryArea.Six
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoU11 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open LC.Fermi

def depthRate (γ : ℝ → M) (L : ℝ) := derivWithin (depthM ∘ γ) (Icc 0 L)

structure DepthAt (F : ℝ → ℝ) (L B k t : ℝ) : Prop where
  nonneg : 0 ≤ F t
  smooth : DifferentiableWithinAt ℝ F (Icc 0 L) t
  speed : (derivWithin F (Icc 0 L) t)^2 ≤ 1
  twice : DifferentiableWithinAt ℝ (derivWithin F (Icc 0 L)) (Icc 0 L) t
  lower : -B ≤ derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) t
  upper : derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) t ≤
    -k * (1 - (derivWithin F (Icc 0 L) t)^2)

namespace WallTube
variable {p : (I6).boundary M} (b : WallTube p)
local notation "φ" => extChartAt I6 (p:M)
local notation "x₀" => extChartAt I6 (p:M) (p:M)

variable [IsRiemannianManifold I6 M] {B k : ℝ}
local notation "I₀" => Icc (0:ℝ) L
local notation "V₀" => alongChart I6 γ (p:M) (curveVelocity I6 γ (Icc 0 L))

theorem depth_at (hc : (height6.boundaryForm M).lower 1)
    (hl : 0 < L) (hu : UnitSegment γ L) (hi : MapsTo γ (Ioo 0 L) ((I6).interior M))
    (ht : t ∈ I₀) (hp : ∀ᶠ y in 𝓝 (γ t), b.Patch B k y) :
    DepthAt (depthM ∘ γ) L B k t := by
  have hp₀ := hp.self_of_nhds
  have hs := uniqueDiffOn_Icc hl t ht
  have hd := b.coords_rate hc hl hu hi ht hp₀
  have he : derivWithin (depthM ∘ γ) I₀ =ᶠ[𝓝[I₀] t]
      (fun s => fderiv ℝ b.d.depth (φ (γ s)) (V₀ s)) := by
    filter_upwards [self_mem_nhdsWithin,(hu.cont t ht).eventually hp] with s hs' hh
    exact (b.coords_rate hc hl hu hi hs' hh).1.derivWithin (uniqueDiffOn_Icc hl s hs')
  have h₁ := hd.1.derivWithin hs
  have h₂ := hd.2.congr_of_eventuallyEq he h₁
  have hv := (b.coordinates hc hl hu hi ht hp₀.src).2
  refine ⟨dist_nonneg,hd.1.differentiableWithinAt,?_,h₂.differentiableWithinAt,?_,?_⟩
  · rw [h₁,hp₀.grad]
    exact (perpendicular hp₀.metric.pos hp₀.unit (V₀ t)).2.2.trans_eq hv
  · rw [h₂.derivWithin hs]
    simpa only [hv,mul_one] using hp₀.lower (V₀ t)
  · rw [h₂.derivWithin hs,h₁]
    simpa only [hv] using hp₀.upper (V₀ t)
end WallTube

variable [IsRiemannianManifold I6 M] [CompactSpace M]

theorem depth_uniform (hc : (height6.boundaryForm M).lower 1) :
    ∃ B > 0, ∀ k ∈ Ioo (0:ℝ) 1, ∃ δ > 0, ∀ {γ : ℝ → M} {L : ℝ},
      0 < L → UnitSegment γ L → MapsTo γ (Ioo 0 L) ((I6).interior M) →
      γ 0 ∈ (I6).boundary M → ∀ t ∈ Icc 0 L, t < δ → DepthAt (depthM ∘ γ) L B k t := by
  obtain ⟨B,hB,r,hr,h₀⟩ := patch_radius hc (k:=1/2) (by constructor <;> norm_num)
  refine ⟨B,hB,?_⟩
  intro k hk
  obtain ⟨A,_,s,hs,h₁⟩ := patch_radius hc hk
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro γ L hl hu hi hw t ht ht'
  obtain ⟨p,b,hp⟩ := h₀ _ hw
  obtain ⟨q,a,hq⟩ := h₁ _ hw
  have hd : dist (γ t) (γ 0) = t := by
    rw [hu t ht _ (left_mem_Icc.mpr hl.le),sub_zero,abs_of_nonneg ht.1]
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp ht'
  have ha := a.depth_at hc hl hu hi ht ((isOpen_ball.eventually_mem
    (mem_ball.mpr (hd.trans_lt h₃))).mono (fun y h => hq y h))
  have hb := b.depth_at hc hl hu hi ht ((isOpen_ball.eventually_mem
    (mem_ball.mpr (hd.trans_lt h₂))).mono (fun y h => hp y h))
  exact ⟨ha.nonneg,ha.smooth,ha.speed,ha.twice,hb.lower,ha.upper⟩

end BoundaryArea.Six
end
end

/-! ## DepthReverse -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 用反向极坐标的起点微分识别出口余弦。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]

    [IsRiemannianManifold I6 M]

variable [CompactSpace M]
local instance comparisonTwoU12 : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height6.boundaryForm M).lower 1) (c : Dir) (p : (I6).boundary M)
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

def backChord (s : ℝ) := (A₀).F ((ℓ₀-s) • (u:Space 6))

local notation "Γ₀" => backChord hc c p u

include h in
theorem back_data : UnitSegment (Γ₀) ℓ₀ ∧ MapsTo (Γ₀) (Ioo 0 ℓ₀) ((I6).interior M) ∧
    (Γ₀) 0 = (X₀ u:M) := by
  refine ⟨(J₀).unit.backwards le_rfl le_rfl,?_,?_⟩
  · intro t ht
    exact (J₀).inside ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  · rw [backChord,sub_zero]
    exact at_exit hc c p u h

include h in
theorem back_start : depthM ((Γ₀) 0) = 0 ∧
    depthRate (Γ₀) ℓ₀ 0 = b₀ (p,X₀ u) := by
  let x := X₀ u
  let l := ℓ₀
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  let φ := extChartAt I6 (x:M)
  let S := Icc 0 l
  obtain ⟨B,L,hs,hd,_,ha⟩ := polarAt_origin hc c x
  obtain ⟨hv,he⟩ := reversed_path hc c p u h
  obtain ⟨hu,_,h₀⟩ := back_data hc c p u h
  have hl : 0 < l := (J₀).length
  have hz : l • (v:Space 6) ∈ Q.toFlow.D := by
    have hh := hv.2.1
    rw [show dist (x:M) (p:M) = l by unfold l;rw [Shot.length_eq];exact dist_comm _ _] at hh
    exact hh
  have h₁ := initial_chart (A:=Q) (θ:=v) hs hd hl hz
  have h₂ : HasDerivWithinAt (φ ∘ (Γ₀)) (L v) S 0 := by
    apply h₁.congr
    · intro t ht
      have ht' : l-t ∈ Icc 0 l := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
      have hp := he (l-t) ht'
      change (A₀).F ((l-t) • (u:Space 6)) = Q.F ((l-(l-t)) • (v:Space 6)) at hp
      rw [sub_sub_cancel] at hp
      exact congrArg φ hp
    · rw [Function.comp_apply,h₀,zero_smul,Q.origin]
  obtain ⟨b⟩ := wall_tube hc x
  have hi : depthM =ᶠ[𝓝 (x:M)] b.r := (b.identify hc).mono fun _ hh => hh.2.2.2
  have hh : (Γ₀) 0 = (x:M) := h₀
  have hy : depthM ((Γ₀) 0) = 0 := by rw [hh,hi.eq_of_nhds,b.center_zero]
  refine ⟨hy,?_⟩
  have ht : Tendsto (Γ₀) (𝓝[S] 0) (𝓝 (x:M)) := by
    rw [← hh]
    exact hu.cont _ (left_mem_Icc.mpr hl.le)
  have hq : (φ ∘ (Γ₀)) 0 = φ (x:M) := congrArg φ hh
  have hg : DifferentiableAt ℝ b.d.depth ((φ ∘ (Γ₀)) 0) :=
    hq.symm ▸ b.d.depth_smooth.differentiableAt (by norm_num)
  have hu' := (hg.hasFDerivAt.comp_hasDerivWithinAt _ h₂).congr_of_eventuallyEq
    (ht.eventually hi) (show depthM ((Γ₀) 0) = b.r ((Γ₀) 0) by rw [hh,hi.eq_of_nhds])
  change derivWithin (fun x => depthM ((Γ₀) x)) S 0 = inner ℝ (v:Space 6) (c:Space 6)
  rw [hu'.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le)),hq]
  unfold φ
  rw [b.d.wall_pair,span_raw b.ext,ha]

end ExitCoordinates
end BoundaryArea.Six
end
end

/-! ## Rate -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 正交投影足点的速度。法向分量由深度微分给出。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC.Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x w : E} {h : E →L[ℝ] ℝ}

theorem Tube.tangent_rate (d : Tube g h x) (hw : g x w w = 1) :
    h (fderiv ℝ d.foot x w) = 0 ∧
    g x w (fderiv ℝ d.foot x w) = 1 - (fderiv ℝ d.depth x w)^2 := by
  obtain ⟨he,ht,hb,hf⟩ := d.inverse_diff.self_of_nhds w
  rw [d.center,start_diff d.normal] at he
  rw [← hf,← hb] at he
  have hn := (d.on_wall.self_of_nhds d.wall).2
  have h₁ : g x w (inward g h x) = fderiv ℝ d.depth x w := by
    rw [d.gradient.self_of_nhds.1,hn,d.metric.pos.symm]
  have h₂ := congrArg (g x w) he
  rw [map_add,map_smul,smul_eq_mul,h₁,hw] at h₂
  exact ⟨by rw [hf,ht],by linarith only [h₂]⟩

end BoundaryArea.LC.Fermi
end
end

/-! ## WallRate -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 正交投影足点的速度。法向分量由深度微分给出。 -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff
namespace BoundaryArea.LC.Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x w : E} {h : E →L[ℝ] ℝ}

theorem Tube.wall_rate (d : Tube g h x) {q : ℝ → E} {f : E → ℝ} {A : E →L[ℝ] ℝ}
    (hw : g x w w = 1) (hq : HasDerivAt q w 0) (h₀ : q 0 = x)
    (hd : HasFDerivWithinAt f A {z | h z = 0} x)
    (ha : ∀ a, h a = 0 → A a = -g x w a) :
    HasDerivAt (d.depth ∘ q) (fderiv ℝ d.depth x w) 0 ∧
      HasDerivAt (f ∘ d.foot ∘ q) (-(1-(fderiv ℝ d.depth x w)^2)) 0 := by
  have hc : HasFDerivAt d.depth (fderiv ℝ d.depth x) (q 0) := by
    rw [h₀]
    exact (d.depth_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hp : HasFDerivAt d.foot (fderiv ℝ d.foot x) (q 0) := by
    rw [h₀]
    exact (d.foot_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), (d.foot ∘ q) t ∈ {z | h z = 0} := by
    have ht : Tendsto q (𝓝 0) (𝓝 x) := h₀ ▸ hq.continuousAt.tendsto
    exact (ht.eventually d.right).mono fun _ hv => hv.2
  have hf : HasFDerivWithinAt f A {z | h z = 0} ((d.foot ∘ q) 0) := by
    rw [Function.comp_apply,h₀,d.foot_center]
    exact hd
  have hr := hf.comp_hasDerivAt (f:=d.foot ∘ q) 0 (hp.comp_hasDerivAt _ hq) hm
  have hv := d.tangent_rate hw
  rw [ha _ hv.1,hv.2] at hr
  exact ⟨hc.comp_hasDerivAt _ hq,hr⟩

end BoundaryArea.LC.Fermi
end
end

/-! ## Slope -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric
namespace BoundaryArea.Collar

theorem slope_along {L b v : ℝ} (hl : 0 < L)
    {H U G Z : ℝ → ℝ} (hd : HasDerivAt H v 0)
    (hg : HasDerivAt G (-(1-v^2)) 0) (h₀ : G 0 = L)
    (hu : U =ᶠ[𝓝[≥] (0:ℝ)] H) (hz : Z =ᶠ[𝓝[≥] (0:ℝ)] G)
    (hb : derivWithin U (Icc 0 L) 0 = b) :
    Tendsto (fun t => (L-Z t)/t) (𝓝[>] 0) (𝓝 (1-b^2)) := by
  have he := hu.filter_mono (nhdsWithin_mono 0 (Icc_subset_Ici_self (a:=0) (b:=L)))
  have ht := (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he (left_mem_Icc.mpr hl.le))
  have hv : v = b :=
    (ht.derivWithin (uniqueDiffOn_Icc hl _ (left_mem_Icc.mpr hl.le))).symm.trans hb
  have hs : Tendsto (fun t : ℝ => t⁻¹ * (G t - L)) (𝓝[>] 0) (𝓝 (-(1-v^2))) := by
    simpa only [zero_add,h₀,smul_eq_mul] using hg.tendsto_slope_zero_right
  rw [← hv,← neg_neg (1-v^2)]
  apply hs.neg.congr'
  filter_upwards [hz.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t h
  rw [h]
  ring

end BoundaryArea.Collar
end
end

/-! ## Foot -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Six
open LC Intrinsic Rigidity Angle Radial
local notation "I6" => modelWithCornersEuclideanHalfSpace 6
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 6) M] [IsManifold I6 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I6 y)]
    [IsContMDiffRiemannianBundle I6 3 (Space 6) (fun y : M => TangentSpace I6 y)]

    [IsRiemannianManifold I6 M]

variable [CompactSpace M]
local instance footRateTwo : IsContMDiffRiemannianBundle I6 2 (Space 6)
    (fun y : M => TangentSpace I6 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height6.boundaryForm M).lower 1) (c : Dir) (p : (I6).boundary M)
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

local notation "Γ₀" => backChord hc c p u
open LC.Fermi

def footDistance (t : ℝ) := dist (p:M) (footM ((Γ₀) t))

/- 反向弦从出口点出发，速度投到边界后，弦长沿其下降率为切向速度平方。 -/
include h in
theorem foot_slope :
    Tendsto (fun t => (ℓ₀ - footDistance hc c p u t)/t) (𝓝[>] 0)
      (𝓝 (1-(b₀ (p,X₀ u))^2)) := by
  let x := X₀ u
  let φ := extChartAt I6 (x:M)
  let f := fun z => dist (p:M) (φ.symm z)
  have hx : x ∈ regularImage hc c p := ⟨u,h,rfl⟩
  have hd := regular_wall_diff hc c p hx
  haveI : IsContMDiffRiemannianBundle I6 (↑(3:ℕ)) (Space 6)
      (fun y : M => TangentSpace I6 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (φ (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  obtain ⟨b⟩ := tube hm hg' height6.nonzero (height6.zero_height x)
  let B : WallTube x := ⟨g,he,b,convex_wall6 hc he hm⟩
  obtain ⟨hs,_,h₀⟩ := back_data hc c p u h
  have hl : 0 < ℓ₀ := (J₀).length
  have h₁ : (Γ₀) ℓ₀ = (p:M) := by rw [backChord,sub_self,zero_smul,(A₀).origin]
  unfold WallDiff at hd
  obtain ⟨w,hw,_,ha,_,hpath,hv,hq⟩ :=
    d.last_direction he hg' height6.model (height6.zero_height x)
      (height_bent hc x he hm) hl hs h₀ h₁ _ hd.hasFDerivWithinAt
  let q := radial d.e w
  obtain ⟨hdep,hdis⟩ := b.wall_rate (f:=f) hw hv hq hd.hasFDerivWithinAt ha
  have hp : Tendsto (Γ₀) (𝓝[≥] 0) (𝓝 (x:M)) := by
    have hf : Tendsto (Γ₀) (𝓝[Icc 0 ℓ₀] 0) (𝓝 ((Γ₀) 0)) :=
      hs.cont _ (left_mem_Icc.mpr hl.le)
    rw [h₀,nhdsWithin_Icc_eq_nhdsGE hl] at hf
    exact hf
  have heq := hp.eventually (B.identify hc)
  have hU : depthM ∘ (Γ₀) =ᶠ[𝓝[≥] (0:ℝ)] b.depth ∘ q := by
    filter_upwards [heq,hpath] with t ht hh
    change φ ((Γ₀) t) = q t at hh
    exact ht.2.2.2.trans (congrArg b.depth hh)
  have hZ : footDistance hc c p u =ᶠ[𝓝[≥] (0:ℝ)] f ∘ b.foot ∘ q := by
    filter_upwards [heq,hpath] with t ht hh
    change φ ((Γ₀) t) = q t at hh
    change dist (p:M) (footM ((Γ₀) t)) = f (b.foot (q t))
    rw [ht.1,← hh]
    rfl
  have hz : (f ∘ b.foot ∘ q) 0 = ℓ₀ := by
    change f (b.foot (radial d.e w 0)) = _
    rw [hq,b.foot_center,Shot.length_eq]
    unfold f φ
    rw [(extChartAt I6 (x:M)).left_inv (mem_extChartAt_source _)]
  exact Collar.slope_along hl hdep hdis hz hU hZ (back_start hc c p u h).2

end ExitCoordinates
end BoundaryArea.Six
end
end

/-! ## DepthProfile -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 从深度微分不等式推出短弦抛物线估计与统一的弦长余弦比上界。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


structure Profile (F : ℝ → ℝ) (L b B k δ : ℝ) : Prop where
  length : 0 < L
  angle : 0 < b
  unit : b ≤ 1
  lower : 0 < B
  curvature : 0 < k
  width : 0 < δ
  start : F 0 = 0
  slope : derivWithin F (Icc 0 L) 0 = b
  local_bound : ∀ t ∈ Icc 0 L, t < δ → DepthAt F L B k t

theorem slope_step {D : ℝ → ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt F (D s) (Icc 0 t) s) :
    ∃ s ∈ Ioo 0 t, F t = F 0 + D s * t := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F D ht
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  rw [sub_zero,(eq_div_iff ht.ne')] at he
  exact ⟨s,hs,by linarith⟩

namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)

include H
theorem data (ht : t ≤ L) (hδ : t < δ) (s : ℝ) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt F (V₀ s) (Icc 0 t) s ∧ HasDerivWithinAt (V₀) (A₀ s) (Icc 0 t) s ∧
    -B ≤ A₀ s ∧ A₀ s ≤ -k * (1-(V₀ s)^2) ∧ A₀ s ≤ 0 := by
  have hu := H.local_bound s ⟨hs.1,hs.2.trans ht⟩ (hs.2.trans_lt hδ)
  exact ⟨hu.smooth.hasDerivWithinAt.mono (Icc_subset_Icc_right ht),
    hu.twice.hasDerivWithinAt.mono (Icc_subset_Icc_right ht),hu.lower,hu.upper,
    hu.upper.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.curvature.le)
      (sub_nonneg.mpr hu.speed))⟩

theorem rate (ht : t ∈ Icc 0 L) (hδ : t < δ) :
    b-B*t ≤ V₀ t ∧ V₀ t ≤ b := by
  rcases ht.1.eq_or_lt with e|h
  · rw [← e,H.slope,mul_zero,sub_zero]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).2.1)
  obtain ⟨_,_,hl,_,hu⟩ := H.data ht.2 hδ s (Ioo_subset_Icc_self hs)
  rw [he,H.slope]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl h.le]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hu h.le]

theorem value (ht : t ∈ Icc 0 L) (hδ : t < δ) :
    (b-B*t)*t ≤ F t ∧ F t ≤ b*t := by
  rcases ht.1.eq_or_lt with e|h
  · simp [← e,H.start]
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).1)
  obtain ⟨hl,hu⟩ := H.rate ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
  rw [he,H.start,zero_add]
  exact ⟨mul_le_mul_of_nonneg_right ((sub_le_sub_left
    (mul_le_mul_of_nonneg_left hs.2.le H.lower.le) _).trans hl) h.le,
    mul_le_mul_of_nonneg_right hu h.le⟩
end Profile

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)
include H

theorem rate_drop (ht : t ∈ Icc 0 L) (hδ : t < δ)
    (ha : ∀ s ∈ Ioo 0 t, A₀ s ≤ -a) : V₀ t ≤ b-a*t := by
  rcases ht.1.eq_or_lt with e|h
  · rw [← e,H.slope,mul_zero,sub_zero]
  obtain ⟨s,hs,he⟩ := slope_step h (fun u hu => (H.data ht.2 hδ u hu).2.1)
  rw [he,H.slope]
  linarith [mul_le_mul_of_nonneg_right (ha s hs) h.le]

theorem parabola (ht : t ∈ Icc 0 L) (hδ : t < δ)
    (ha : ∀ s ∈ Ioo 0 t, A₀ s ≤ -a) : F t ≤ b*t-a*t^2/2 := by
  rcases ht.1.eq_or_lt with e|h
  · simp [← e,H.start]
  let W := fun s => F s - (b*s-a*s^2/2)
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt W (V₀ s - (b-a*s)) (Icc 0 t) s := by
    have hp : HasDerivAt (fun s => b*s-a*s^2/2) (b-a*s) s := by
      have he := ((hasDerivAt_id' s).const_mul b).sub
        ((((hasDerivAt_id' s).pow 2).const_mul a).div_const 2)
      convert he using 1
      norm_num
      ring
    exact (H.data ht.2 hδ s hs).1.sub hp.hasDerivWithinAt
  obtain ⟨s,hs,he⟩ := slope_step (D:=fun s => V₀ s - (b-a*s)) h hd
  have hv := H.rate_drop (a:=a) ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
    (fun u hu => ha u ⟨hu.1,hu.2.trans hs.2⟩)
  have hz : W 0 = 0 := by simp [W,H.start]
  have h₁ : W t ≤ 0 := by
    rw [he,hz,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) h.le
  exact sub_nonpos.mp h₁

theorem acute (ht : t ∈ Icc 0 L) (hδ : t < δ) (hb : B*t ≤ b/2) :
    b/2 ≤ V₀ t ∧ V₀ t ≤ b - k*(1-b^2)*t := by
  refine ⟨by linarith [(H.rate ht hδ).1],H.rate_drop ht hδ ?_⟩
  intro s hs
  have h₁ := (H.data ht.2 hδ s (Ioo_subset_Icc_self hs)).2.2.2.1
  have h₂ := H.rate ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hs.2.trans hδ)
  have hh : 0 ≤ V₀ s := by
    linarith [H.angle,mul_le_mul_of_nonneg_left hs.2.le H.lower.le]
  rw [neg_mul] at h₁
  exact h₁.trans (neg_le_neg (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ hh h₂.2 2) _) H.curvature.le))

end Profile

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


theorem length_control {D : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ C > 0, ∀ {F : ℝ → ℝ} {L b}, Profile F L b B (1/2) δ → L ≤ D → L ≤ C*b := by
  let T := min (δ/2) (1/(2*B))
  have hT : 0 < T := by unfold T;positivity
  have h₀ : T < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h₁ : B*T ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      (show T ≤ 1/(2*B) from min_le_right _ _)
    linarith
  let C := max (2*D) (max 8 (8*D/T))
  have hc : 2*D ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,?_⟩
  intro F L b H hL
  have hb := H.angle
  rcases le_total (1/2) b with he|he
  · exact hL.trans ((show D ≤ 2*D*b by nlinarith).trans (mul_le_mul_of_nonneg_right hc hb.le))
  let t := min L T
  have ht : 0 < t := lt_min H.length hT
  have hu : t ∈ Icc 0 L := ⟨ht.le,min_le_left _ _⟩
  have hv : t ≤ T := min_le_right _ _
  have hd := hv.trans_lt h₀
  have hh := (H.local_bound t hu hd).nonneg.trans (H.parabola (a:=1/4) hu hd (by
    intro s hs
    have hq := H.rate ⟨hs.1.le,hs.2.le.trans hu.2⟩ (hs.2.trans hd)
    have hn : -(1/2) ≤ derivWithin F (Icc 0 L) s := by
      linarith [mul_le_mul_of_nonneg_left (hs.2.le.trans hv) hB.le]
    have hp := (H.data hu.2 hd _ (Ioo_subset_Icc_self hs)).2.2.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hq.2.trans he)) (sub_nonneg.mpr hn)]))
  have ha : t ≤ 8*b := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  rcases le_total L T with h|h
  · rw [show t = L from min_eq_left h] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hb.le)
  · rw [show t = T from min_eq_right h] at ha
    have hm : D ≤ 8*D/T*b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hT]
      linarith [mul_le_mul_of_nonneg_left ha hD.le]
    exact hL.trans (hm.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hb.le))

end BoundaryArea.Collar
end
end

/-! ## DepthCrossing -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
/-! 选择统一截断常数，证明正横截角的交点存在、唯一以及有限步长的估计。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


structure Crossing (F : ℝ → ℝ) (L b k δ K r t : ℝ) : Prop where
  step : t ∈ Ioo 0 L
  small : t < δ
  target : F t = r
  pos : 0 < derivWithin F (Icc 0 L) t
  near : b*t ≤ 2*r
  depth : r ≤ b*t
  quadratic : b*t ≤ r + K*t^2
  angle : derivWithin F (Icc 0 L) t ≤ b - k*(1-b^2)*t

def Large (B C K : ℝ) : Prop :=
  0 < K ∧ B ≤ K ∧ C ≤ K ∧ 2*C ≤ K ∧ 4*B*C ^ 2 ≤ K

theorem large_exists (B C : ℝ) : ∃ K, Large B C K := by
  exact ⟨max 1 (max B (max C (max (2*C) (4*B*C ^ 2)))),by unfold Large;grind⟩

variable {C : ℝ}

theorem step_size (hL : 0 < L) (hb : 0 < b) (hδ : 0 < δ) (hC : 0 < C)
    (hc : L ≤ C*b) (hK : Large B C K) (hr : 0 < r) (hr' : r < δ^2/(2*C))
    (ht : K*r < L^2) :
    0 < 2*r/b ∧ 2*r/b < L ∧ 2*r/b < δ ∧ B*(2*r/b) ≤ b/2 := by
  have h₁ : 2*C*r < L*(C*b) :=
    (mul_le_mul_of_nonneg_right hK.2.2.2.1 hr.le).trans_lt
      (ht.trans_le (by rw [sq];exact mul_le_mul_of_nonneg_left hc hL.le))
  have h₂ : 2*r/b < L := by
    rw [div_lt_iff₀ hb]
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith
  refine ⟨by positivity,h₂,?_,?_⟩
  · rcases lt_or_ge L δ with h|h
    · exact h₂.trans h
    · rw [div_lt_iff₀ hb]
      apply lt_of_mul_lt_mul_left _ hC.le
      rw [lt_div_iff₀ (by positivity)] at hr'
      linarith [mul_le_mul_of_nonneg_left (h.trans hc) hδ.le]
  · have h₃ : 4*B*C ^ 2*r < (C*b)^2 :=
      (mul_le_mul_of_nonneg_right hK.2.2.2.2 hr.le).trans_lt
        (ht.trans_le (pow_le_pow_left₀ hL.le hc 2))
    rw [← mul_div_assoc,div_le_iff₀ hb]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hC)
    linarith

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)
include H

theorem crossing {C : ℝ} (hC : 0 < C) (hc : L ≤ C*b) (hK : Large B C K)
    (hr : 0 < r) (hr' : r < δ^2/(2*C)) (ht : K*r < L^2) :
    ∃ t, Crossing F L b k δ K r t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := step_size H.length H.angle H.width hC hc hK hr hr' ht
  let T := 2*r/b
  have h₅ : b*T = 2*r := by unfold T;field_simp [H.angle.ne']
  have h₆ : r ≤ F T := by
    have he := (H.value ⟨h₁.le,h₂.le⟩ h₃).1
    have hf := mul_le_mul_of_nonneg_right h₄ h₁.le
    unfold T at h₅ ⊢
    linarith
  have hf : ContinuousOn F (Icc 0 T) := fun t h =>
    (H.data h₂.le h₃ t h).1.continuousWithinAt
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc h₁.le hf
    (show r ∈ Icc (F 0) (F T) from ⟨H.start.symm ▸ hr.le,h₆⟩)
  have ht₀ : 0 < t := lt_of_le_of_ne ht'.1 (by
    intro e;rw [← e,H.start] at he;exact hr.ne he)
  have htL := ht'.2.trans_lt h₂
  have hd := ht'.2.trans_lt h₃
  have hm : B*t ≤ b/2 := (mul_le_mul_of_nonneg_left ht'.2 H.lower.le).trans h₄
  obtain ⟨hv,ha⟩ := H.acute ⟨ht₀.le,htL.le⟩ hd hm
  obtain ⟨hl,hu⟩ := H.value ⟨ht₀.le,htL.le⟩ hd
  refine ⟨t,⟨ht₀,htL⟩,hd,he,(half_pos H.angle).trans_le hv,
    (mul_le_mul_of_nonneg_left ht'.2 H.angle.le).trans_eq h₅,he.symm.trans_le hu,?_,ha⟩
  linarith [mul_le_mul_of_nonneg_right hK.2.1 (sq_nonneg t)]

end Profile

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

open BoundaryArea.Six
variable {F V : ℝ → ℝ} {L b B k δ r K t a : ℝ}


namespace Profile
variable (H : Profile F L b B k δ)
local notation "V₀" => derivWithin F (Icc 0 L)
local notation "A₀" => derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L)
include H

theorem before {s : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < L) (hδ : t < δ)
    (hp : 0 < V₀ t) : F s < F t := by
  have hd (a : ℝ) (ha : a ∈ Icc s t) :
      HasDerivAt F (V₀ a) a ∧ HasDerivAt (V₀) (A₀ a) a ∧ A₀ a ≤ 0 := by
    have hn := Icc_mem_nhds (hs.trans_le ha.1) (ha.2.trans_lt ht)
    have h := H.local_bound a ⟨(hs.trans_le ha.1).le,(ha.2.trans_lt ht).le⟩ (ha.2.trans_lt hδ)
    exact ⟨h.smooth.hasDerivWithinAt.hasDerivAt hn,h.twice.hasDerivWithinAt.hasDerivAt hn,
      h.upper.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.curvature.le)
      (sub_nonneg.mpr h.speed))⟩
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope F (V₀) hst
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).1)
  have hm : Icc a t ⊆ Icc s t := Icc_subset_Icc_left ha.1.le
  obtain ⟨u,hu,hv⟩ := exists_hasDerivAt_eq_slope (V₀) (A₀) ha.2
    (fun x hx => (hd x (hm hx)).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hm (Ioo_subset_Icc_self hx))).2.1)
  have hn := (hd u (hm (Ioo_subset_Icc_self hu))).2.2
  rw [hv,div_le_iff₀ (sub_pos.mpr ha.2),zero_mul] at hn
  have hpos := hp.trans_le (sub_nonpos.mp hn)
  rw [he,lt_div_iff₀ (sub_pos.mpr hst),zero_mul] at hpos
  exact sub_pos.mp hpos

theorem single {s : ℝ} (hs : s ∈ Ioo 0 L) (ht : t ∈ Ioo 0 L) (hs' : s < δ) (ht' : t < δ)
    (hv : 0 < V₀ s) (hu : 0 < V₀ t) (he : F s = F t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact ((H.before hs.1 h ht.2 ht' hu).ne he).elim
  · exact h
  · exact ((H.before ht.1 h hs.2 hs' hv).ne he.symm).elim

end Profile

end BoundaryArea.Collar
end
end
