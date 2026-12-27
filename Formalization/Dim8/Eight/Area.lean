import Eight.Parallel
import Eight.TwoPoint
import Eight.Proxy

attribute [local irreducible] Matrix.detRowAlternating

/-! 最短弦上两端余弦的联合可测代表，以及单位下界下的面积比较和刚性。 -/

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 8) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]
variable {b B : I.boundary M × I.boundary M → ℝ} {K : ℝ}
local notation "c₈" => referenceDir
local notation "Σ₈" => I.boundary M
local notation "σ₈" => directions 7 c₈
local notation "μ₈" => surface (Σ₈)

theorem IndexCover.by_slices [IsFiniteMeasure (μ₈)]
    (s : ∀ p, IndexCover c₈ b p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices)
    (mB : Measurable B)
    (hz : ∀ p, Collar.Spectral (μ₈) (fun x => half (p,x)) (fun x => B (p,x)))
    (hl : ∀ p u, ((s p).D u).det ≠ 0 →
      B (p,(s p).X u) = b (p,(s p).X u) ∧ B ((s p).X u,p) = Eighth.rayCos u) :
    (μ₈).real univ ≤ 2*(σ₈).real univ ∧
    ((μ₈).real univ = 2*(σ₈).real univ →
      ∀ᵐ p ∂μ₈, ∀ᵐ u ∂σ₈, 0 < |((s p).D u).det| ∧
        half (p,(s p).X u) = Eighth.rayCos u ∧ (s p).J u = (2*half (p,(s p).X u))^7) := by
  haveI := dim_eight
  haveI := dir_finite (m:=7) c₈
  let F := fun p => (s p).X
  let D := fun p u => |((s p).D u).det|
  let β := fun p u => b (p,F p u)
  have hm : Measurable (half (S:=Σ₈)) := by unfold half; fun_prop
  have hf (p) : (μ₈) = Measure.map (F p) ((σ₈).withDensity fun u => ENNReal.ofReal (D p u)) :=
    (s p).localMap.formula (m:=7) (by simp [Space]) (facing_open c₈).measurableSet
      (s p).inward (s p).full
  have hg (p) : ∀ᵐ y ∂μ₈, ∃ u, 0 < D p u ∧ F p u = y := by
    filter_upwards [(s p).full] with y hy
    obtain ⟨u,hu,rfl⟩ := hy
    exact ⟨u,abs_pos.mpr hu,rfl⟩
  refine Collar.compare (μ:=σ₈) (ν:=μ₈) (F:=F) (D:=D) (b:=β) hm mB
    (fun x y => by simp only [half,dist_comm x y])
    (fun p => (s p).localMap.mx) (fun p => (s p).localMap.mw)
    (fun _ _ => abs_nonneg _) hf hg Eighth.ang_int Eighth.cos_ae Eighth.ang_norm
    (angle_positive c₈).le hz a ?_
  intro p u hu
  have hh := abs_pos.mp hu
  obtain ⟨ht,hb,hu',hD⟩ := h p u hh
  obtain ⟨h₀,h₁⟩ := hl p u hh
  exact ⟨pos_of_mul_pos_right ht (by norm_num),⟨hb,hu'⟩,hD,h₀,h₁,
    Eighth.cos_face ((s p).inward hh)⟩

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Space 8) H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsRiemannianManifold I M] [IsManifold I 1 M] [CompactSpace M]
variable {b B : I.boundary M × I.boundary M → ℝ} {K : ℝ}
local notation "c₈" => referenceDir
local notation "Σ₈" => I.boundary M
local notation "σ₈" => directions 7 c₈
local notation "μ₈" => surface (Σ₈)

theorem slice_area8 {ι : Type*} [Countable ι]
    (e : Parametrization (Σ₈) 7 ι) [Nonempty (Σ₈)] (hs : ShortCharts (I.interior M))
    (s : ∀ p, IndexCover c₈ b p)
    (h : ∀ p, (s p).admissible) (a : ∀ p, (s p).hasSlices)
    (mB : Measurable B)
    (hz : ∀ p, Collar.Spectral (μ₈) (fun x => half (p,x)) (fun x => B (p,x)))
    (hl : ∀ p u, ((s p).D u).det ≠ 0 →
      B (p,(s p).X u) = b (p,(s p).X u) ∧ B ((s p).X u,p) = Eighth.rayCos u) :
    let A := (μH[(7:ℝ)] (Σ₈)).toReal
    let S := (μH[(7:ℝ)] (sphere (0:Space 8) 1)).toReal
    A ≤ S ∧ (A = S ↔ RoundAt (I.interior M) (0:Space 8) 1) := by
  haveI := dim_eight
  haveI := dir_finite (m:=7) c₈
  haveI : CompactSpace (Σ₈) := by
    have h : IsClosed (I.boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := e.finite
  obtain ⟨hp,hq⟩ := IndexCover.by_slices s h a mB hz hl
  have ha := total_area I M
  rw [ModelWithCorners.compl_interior] at ha
  have ht : 2*(σ₈).real univ = (μH[(7:ℝ)] (sphere (0:Space 8) 1)).toReal :=
    by simpa using half_area (m:=7) c₈
  have hi : Round (I.interior M) (c₈:Space 8) ↔ RoundAt (I.interior M) (0:Space 8) 1 := by
    simpa using round_scale (c := (c₈:Space 8)) (O:=I.interior M) (Equiv.refl M)
      (show (0:ℝ) < 1 by norm_num) (by simp)
  dsimp only
  refine ⟨ha.symm.trans_le (hp.trans_eq ht),?_,?_⟩
  · intro he
    have he' := ha.trans (he.trans ht.symm)
    haveI : NeZero (μ₈) := ⟨by
      intro h₀
      have hv := angle_positive c₈
      rw [← he',h₀] at hv
      simp at hv⟩
    obtain ⟨p,hp'⟩ := (hq he').exists
    apply hi.mp
    let f := (s p).flow.fan hs (Angle.unit c₈)
    apply f.round _ ((s p).flow.charts hs (Angle.unit c₈))
    apply f.all_good (fun u : Dir => (u:Space 8)) (dir_support (m:=7) c₈)
    filter_upwards [hp'] with u hu
    exact (s p).rigid u (abs_pos.mp hu.1) hu.2.1 hu.2.2 hs
  · intro hr
    have he := (hi.mpr hr).hausdorff 7
    rw [ModelWithCorners.compl_interior,shifted_sphere] at he
    simpa using congrArg ENNReal.toReal he

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance bridge_two_Link1 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p
local notation "E₀" => naturalCoordinates hc c
open ExitCoordinates ExitProjection LC.Fermi

theorem starts_depth {x : (I8).boundary M} {v : Dir} (h : Hits (A₀).toFlow v x) :
    let γ := fun t : ℝ => (A₀).F (t • (v:Space 8))
    depthM (γ 0) = 0 ∧ HasDerivWithinAt (depthM ∘ γ)
      (inner ℝ (v:Space 8) (c:Space 8)) (Icc 0 (dist (p:M) (x:M))) 0 := by
  let γ := fun t : ℝ => (A₀).F (t • (v:Space 8))
  let φ := extChartAt I8 (p:M)
  let S := Icc 0 (dist (p:M) (x:M))
  have hh : γ 0 = (p:M) := by unfold γ; rw [zero_smul,(A₀).origin]
  obtain ⟨B,L,hs,hd,_,ha⟩ := polarAt_origin hc c p
  have h₂ : HasDerivWithinAt (φ ∘ γ) (L v) S 0 :=
    initial_chart (A:=A₀) (θ:=v) hs hd h.1 h.2.1
  obtain ⟨b⟩ := wall_tube hc p
  have hi : depthM =ᶠ[𝓝 (p:M)] b.r := (b.identify hc).mono fun _ hy => hy.2.2.2
  have ht : Tendsto γ (𝓝[S] 0) (𝓝 (p:M)) := by
    rw [← hh]
    exact h.unit.cont _ (left_mem_Icc.mpr h.1.le)
  have hq : (φ ∘ γ) 0 = φ (p:M) := congrArg φ hh
  have hg : DifferentiableAt ℝ b.d.depth ((φ ∘ γ) 0) :=
    hq.symm ▸ b.d.depth_smooth.differentiableAt (by norm_num)
  have hu := (hg.hasFDerivAt.comp_hasDerivWithinAt _ h₂).congr_of_eventuallyEq
    (ht.eventually hi) (show depthM (γ 0) = b.r (γ 0) by rw [hh,hi.eq_of_nhds])
  refine ⟨show depthM (γ 0) = 0 by rw [hh,hi.eq_of_nhds,b.center_zero],?_⟩
  rw [hq] at hu
  unfold φ at hu
  rw [b.d.wall_pair,span_raw b.ext,← ha] at hu
  exact hu

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance bridge_two_Link2 : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p
local notation "E₀" => naturalCoordinates hc c
open ExitCoordinates ExitProjection LC.Fermi

theorem forward_slice {u : Dir} (h : u ∈ regularDirs D₀ p) :
    ∀ r ∈ Ioo 0 (dist (p:M) (X₀ u:M)),
      Proxy.Slice r ((p:M),(X₀ u:M)) = {(A₀).F (r • (u:Space 8))} := by
  let x := X₀ u
  let l := dist (p:M) (x:M)
  let γ := fun t : ℝ => (A₀).F (t • (u:Space 8))
  have hu : Hits (A₀).toFlow u x := (E₀).actual_hit hc c p h
  have hp : γ 0 = (p:M) := by unfold γ; rw [zero_smul,(A₀).origin]
  have hx : γ l = (x:M) := hu.2.2
  apply Proxy.unique_slice (γ:=γ) _ rfl hu.unit hp hx
  · intro β hb h₀ h₁
    obtain ⟨_,_,_,k,_⟩ := (polarAt_full hc c p).localDisk
    obtain ⟨w,_,hw,hw'⟩ := k.realizes hu.1 β hb h₀
    have hh : Hits (A₀).toFlow w x := ⟨hu.1,by rw [k.shortest]; exact hw,
      (hw' l (right_mem_Icc.mpr hu.1.le)).trans h₁⟩
    have hs := (first_direction_spec hc c p (x:=x) ⟨u,h,rfl⟩).2
    have heq : w = u := ((hs w).mp hh).trans ((hs u).mp hu).symm
    subst w
    exact fun t ht => hw' t ht
  · intro y z hy
    obtain ⟨α,h₀,h₁,ha,_⟩ := unit_segment (wall_short hc) hy
    exact ⟨α,ha,h₀,h₁⟩

def measuredCos (z : ((I8).boundary M) × ((I8).boundary M)) :=
  Proxy.angle depthM ((z.2:M),(z.1:M))

theorem proxy_agrees {u : Dir} (h : u ∈ regularDirs D₀ p) :
    measuredCos (p,X₀ u) = b₀ (p,X₀ u) ∧
    measuredCos (X₀ u,p) = inner ℝ (u:Space 8) (c:Space 8) := by
  let x := X₀ u
  let l := dist (p:M) (x:M)
  let v := incoming hc c D₀ x p
  let Q := polarAt hc c x
  have hu : Hits (A₀).toFlow u x := (E₀).actual_hit hc c p h
  obtain ⟨hv,he⟩ := reversed_path hc c p u h
  obtain ⟨hf,hd⟩ := starts_depth hc c p hu
  obtain ⟨hf',hd'⟩ := starts_depth hc c x hv
  have hr := forward_slice hc c p h
  have hn : ∀ y : M, 0 ≤ depthM y := fun _ => dist_nonneg
  refine ⟨?_,Proxy.read_angle hu.1 hn hf hd hr⟩
  apply Proxy.read_angle hv.1 hn hf' hd'
  rw [Shot.length_eq] at he
  rw [dist_comm (x:M) (p:M)]
  intro t ht
  have ht' : l-t ∈ Ioo 0 l := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  rw [Proxy.slice_flip (show dist (p:M) (x:M) = l from rfl),hr _ ht']
  have e := he (l-t) (Ioo_subset_Icc_self ht')
  change (A₀).F ((l-t) • (u:Space 8)) = Q.F ((l-(l-t)) • (v:Space 8)) at e
  rw [sub_sub_cancel] at e
  exact congrArg singleton e

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [CompactSpace M]

variable [Nonempty ((I8).boundary M)]

theorem depthM_eq_inf (y : M) : depthM y = infDist y ((I8).boundary M) := by
  have h : IsClosed ((I8).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (open_inside I8 M).isClosed_compl
  have he : ∃ q ∈ (I8).boundary M, ∀ z ∈ (I8).boundary M, dist q y ≤ dist z y := by
    obtain ⟨q,hq,hmin⟩ := h.isCompact.exists_isMinOn
      (Set.nonempty_coe_sort.mp inferInstance)
      (show ContinuousOn (fun z => dist z y) ((I8).boundary M) from
        (continuous_id.dist continuous_const).continuousOn)
    exact ⟨q,hq,fun _ hz => hmin hz⟩
  rw [depthM,footM,dif_pos he,dist_comm]
  apply le_antisymm
  · apply (le_infDist (Set.nonempty_coe_sort.mp (inferInstance : Nonempty ((I8).boundary M)))).mpr
    intro z hz
    rw [dist_comm y,dist_comm y]
    exact he.choose_spec.2 _ hz
  exact infDist_le_dist_of_mem he.choose_spec.1

variable [MeasurableSpace M] [BorelSpace M]

theorem measuredCos_meas :
    Measurable (measuredCos (M:=M)) := by
  have hd : Continuous (depthM (M:=M)) := by
    rw [show depthM (M:=M) = fun y => infDist y ((I8).boundary M) from funext depthM_eq_inf]
    exact continuous_infDist_pt _
  have hm := Proxy.meas_angle hd
  exact hm.comp (show Measurable (fun z : (I8).boundary M × (I8).boundary M =>
    ((z.2:M),(z.1:M))) by fun_prop)

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance bridge_two_Uniform : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p
local notation "E₀" => naturalCoordinates hc c
open ExitCoordinates ExitProjection LC.Fermi

open Collar

theorem uniform_K (hr : RicciSign I8 M) :
    ∃ K > 0, ∀ p : (I8).boundary M, ∀ v ∈ regularDirs (exitMatrix hc c) p,
      2*half (p,landing hc c D₀ p v) ≤ K*b₀ (p,landing hc c D₀ p v) := by
  obtain ⟨B,hB,hd⟩ := depth_uniform hc
  obtain ⟨s,hs,hs'⟩ := hd (1/2) (by constructor <;> norm_num)
  obtain ⟨C,hC,hc'⟩ := length_control (show 0 < diam (univ : Set M) + 1 from
    add_pos_of_nonneg_of_pos diam_nonneg one_pos) hs hB
  refine ⟨C,hC,?_⟩
  intro q v h
  have hp : Profile (depthM ∘ backChord hc c q v) (2*half (q,landing hc c D₀ q v))
      (b₀ (q,landing hc c D₀ q v)) B (1/2) s := by
    obtain ⟨hl,hb,hu,_⟩ := density_inward hc c q v h hr
    obtain ⟨hst,hv⟩ := back_start hc c q v h
    obtain ⟨hseg,hi,he⟩ := back_data hc c q v h
    exact ⟨hl,hb,hu,hB,by norm_num,hs,hst,hv,hs' hl hseg hi
      (by rw [he];exact (landing hc c D₀ q v).property)⟩
  apply hc' hp
  rw [Shot.length_eq]
  exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
    (le_add_of_nonneg_right zero_le_one)

end BoundaryArea.Eight
end

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
open MeasureTheory Metric Matrix Set Filter Manifold Bundle Topology
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open Radial Rigidity Intrinsic Angle LC
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance bridge_two_Join : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

variable (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)
local notation "D₀" => exitMatrix hc c
local notation "X₀" => landing hc c D₀ p
local notation "b₀" => cosine hc c D₀
local notation "A₀" => polarAt hc c p
local notation "E₀" => naturalCoordinates hc c
open ExitCoordinates ExitProjection LC.Fermi

variable [MeasurableSpace M] [BorelSpace M]
local notation "c₈" => referenceDir

theorem area_from_slices8 [Nonempty ((I8).boundary M)] (hr : RicciSign I8 M)
    (hs : ∀ q w, innerSlices hc c₈ q w)
    (hz : ∀ q, Collar.Spectral (surface ((I8).boundary M)) (fun x => half (q,x))
      (fun x => measuredCos (q,x))) :
    let A := (μH[(7:ℝ)] ((I8).boundary M)).toReal
    let S := (μH[(7:ℝ)] (sphere (0:Space 8) 1)).toReal
    A ≤ S ∧ (A = S ↔ RoundAt ((I8).interior M) (0:Space 8) 1) := by
  apply slice_area8 (finiteCharts M) (wall_short hc)
    (fun q => comparisonCover hc c₈ q (geometricLink hc c₈ q) hr (flat_pull hc c₈ q))
    _ hs measuredCos_meas hz
  · intro q v hv
    exact proxy_agrees hc c₈ q hv
  intro q
  dsimp only [IndexCover.admissible, IndexCover.J, comparisonCover]
  intro v hv
  have h := density_inward hc c₈ q v hv hr
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end BoundaryArea.Eight
end
