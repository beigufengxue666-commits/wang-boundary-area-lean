import BoundaryArea.ChordSecond

/-! Christoffel 变换律消去二阶坐标差。内点处两片端点相对中心图的距离都是 o(r²)。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {g : E → Form E} {x : E}

open Asymptotics

theorem seam_error {f f' : ℝ → E} (hf : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt f (f' r) r)
    (h₀ : f 0 = 0) (h₁ : f' 0 = 0) (h₂ : HasDerivAt f' 0 0) :
    f =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  obtain ⟨ε,hε,he⟩ := eventually_nhds_iff_ball.mp hf
  have h : f' =o[𝓝 (0:ℝ)] (fun r => (r-0)^1) := by
    simpa only [h₁,smul_zero,sub_zero,pow_one] using hasDerivAt_iff_isLittleO.mp h₂
  have hg := (convex_ball (0:ℝ) ε).isLittleO_pow_succ_real (mem_ball_self hε)
    (fun r hr => (he r hr).hasDerivWithinAt) (h.mono nhdsWithin_le_nhds)
  simpa only [nhdsWithin_eq_nhds.mpr (ball_mem_nhds (0:ℝ) hε),h₀,sub_zero] using hg

theorem parab_change {T : E → E} {y z v w : E}
    (h : ContDiffAt ℝ 2 T x) (hv : fderiv ℝ T x y = v)
    (hw : fderiv ℝ (fderiv ℝ T) x y y + fderiv ℝ T x z = w) :
    (fun r => T (parab x y z r) - parab (T x) v w r) =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let p := parab x y z
  have hp : p 0 = x := parab_zero _ _ _
  have hT : ContDiffAt ℝ 2 T (p 0) := by rw [hp]; exact h
  let D := fun r => fderiv ℝ T (p r) (y + r • z) - (v + r • w)
  apply seam_error (f':=D)
  · filter_upwards [(parab_initial x y z).continuousAt.eventually (hT.eventually (by simp))]
      with r hr
    exact (((hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (parab_rate x y z r)).fun_sub (parab_rate (T x) v w r))
  · rw [parab_zero,parab_zero,sub_self]
  · simp only [D,hp,zero_smul,add_zero,hv,sub_self]
  · have hd := ((hT.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have hh := hd.comp_hasDerivAt (f:=p) (0:ℝ) (parab_initial x y z)
    have hu := (hh.clm_apply (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add y)).fun_sub
      (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v)
    simp only [zero_smul,add_zero,one_smul,Function.comp_apply,hp,hw,sub_self] at hu
    exact hu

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}
open Asymptotics

def bendPoint (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] (p x : M) (u : E) :=
  let z := extChartAt I p x
  parab z u (-gammaOn (metricIn I p) (range I) z u u)

theorem coord_seam (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source) (hi : x ∈ I.interior M) (u : E) :
    (fun r => (extChartAt I q ∘ (extChartAt I p).symm) (bendPoint I p x u r) -
      bendPoint I q x (tangentCoordChange I p q x u) r) =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let T := extChartAt I q ∘ (extChartAt I p).symm
  let z := extChartAt I p x
  have hn : range I ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp (interior_chart hp hi)
  have ht : ContDiffAt ℝ 2 T z := ((change_smooth hp hq).contDiffAt hn).of_le (by norm_num)
  have hd : fderiv ℝ T z = tangentCoordChange I p q x :=
    ((hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩).hasFDerivAt hn).fderiv
  let v := tangentCoordChange I p q x u
  have e : T z = extChartAt I q x := by simp only [T,z,Function.comp_apply,(extChartAt I p).left_inv hp]
  have hch := connection_change hp hq hi u u
  have h := parab_change (y:=u) (z:= -gamma (metricIn I p) z u u)
    (v:=v) (w:= -gamma (metricIn I q) (extChartAt I q x) v v) ht
    (by rw [hd]) (by
      have he : fderiv ℝ (fderiv ℝ T) z u u =
          tangentCoordChange I p q x (gamma (metricIn I p) z u u) -
          gamma (metricIn I q) (extChartAt I q x) v v := eq_sub_of_add_eq hch
      rw [he,hd,map_neg]
      abel)
  rw [e] at h
  simp only [bendPoint,gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hp hi)),gammaOn_eq (mem_interior_iff_mem_nhds.mp (interior_chart hq hi))]
  exact h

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    {p q x : M}
open Asymptotics

variable [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E] in
theorem bend_tendsto (p x : M) (u : E) :
    Tendsto (bendPoint I p x u) (𝓝 0) (𝓝 (extChartAt I p x)) := by
  let y := extChartAt I p x
  have h := (parab_initial y u (-gammaOn (metricIn I p) (range I) y u u)).continuousAt.tendsto
  rw [parab_zero] at h
  exact h

theorem metric_seam (hp : x ∈ (extChartAt I p).source) (hi : x ∈ I.interior M) (u : E) :
    (fun r => dist ((extChartAt I p).symm (bendPoint I p x u r))
      ((extChartAt I x).symm (bendPoint I x x (tangentCoordChange I p x x u) r)))
       =o[𝓝 (0:ℝ)] (fun r => r^2) := by
  let y := extChartAt I x x
  let A := (extChartAt I p).symm ∘ bendPoint I p x u
  let B := bendPoint I x x (tangentCoordChange I p x x u)
  have ha : Tendsto A (𝓝 0) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm' hp).tendsto.comp (bend_tendsto (I:=I) p x u)
    rwa [(extChartAt I p).left_inv hp] at h
  have hb : Tendsto B (𝓝 0) (𝓝 y) := bend_tendsto _ _ _
  have hc := (continuousAt_extChartAt (I:=I) x).tendsto.comp ha
  obtain ⟨r,hr,K,hK⟩ := chart_lipschitz I x
  have hm : ball y r ∩ range I ∈ 𝓝 y :=
    inter_mem (ball_mem_nhds _ hr) (mem_interior_iff_mem_nhds.mp hi)
  have he := coord_seam hp (mem_extChartAt_source x) hi u
  refine IsBigO.trans_isLittleO ?_ he
  apply isBigO_iff.mpr
  refine ⟨K,?_⟩
  filter_upwards [ha (extChartAt_source_mem_nhds (I:=I) x),hc hm,hb hm] with a h₁ h₂ h₃
  have h := hK.2.dist_le_mul (extChartAt I x (A a)) h₂ (B a) h₃
  rw [(extChartAt I x).left_inv (show A a ∈ (extChartAt I x).source from h₁),dist_eq_norm] at h
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact h

end BoundaryArea.LC
end
