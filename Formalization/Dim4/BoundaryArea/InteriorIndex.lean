import BoundaryArea.SeamComparison

/-! 在开弦内以真实曲线比较距离，再消去任意小的二阶误差，得到带折点的指标型非负性。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p : M}

variable [IsRiemannianManifold I M] {a b : ℝ}

theorem patch_bound {z v : ℝ → E} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt z (v t) (Icc a b) t)
    (ht : MapsTo z (Icc a b) (extChartAt I p).target)
    (he : ∀ t ∈ Icc a b, f t = (1 + metricIn I p (z t) (v t) (v t))/2) :
    dist ((extChartAt I p).symm (z a)) ((extChartAt I p).symm (z b)) ≤ ∫ s in a..b, f s := by
  let φ := extChartAt I p
  let c := φ.symm ∘ z
  have hc : ContDiffOn ℝ 1 z (Icc a b) := fun t h =>
    within_one_of_rate (v:=v) h (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ⟨hd u hu,hv u hu⟩)
  have hm : ContMDiffOn 𝓘(ℝ) I 1 c (Icc a b) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.mpr hc) ht
  refine action_bound (I:=I) (γ:=c) hab hf ⟨hm,?_⟩
  intro t h
  have hn := Icc_mem_nhds h.1 h.2
  have hp : c t ∈ φ.source := φ.map_target (ht (Ioo_subset_Icc_self h))
  have hh : extChartAt I p ∘ c =ᶠ[𝓝 t] z := by
    filter_upwards [hn] with s hs
    exact φ.right_inv (ht hs)
  have hk := chart_velocity ((hm.contMDiffAt hn).mdifferentiableAt le_rfl) hp
  dsimp only at hk
  rw [hh.eq_of_nhds,hh.deriv_eq,((hd t (Ioo_subset_Icc_self h)).hasDerivAt hn).deriv] at hk
  rw [he t (Ioo_subset_Icc_self h),hk]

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
   {g : E → Form E} {x : E}

abbrev posJet (p : ℝ × BendData E) := parab p.2.1 p.2.2.1 p.2.2.2.1 p.1
abbrev velJet (p : ℝ × BendData E) := parab p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 p.1

theorem vel_cont : Continuous (velJet (E:=E)) := by unfold velJet parab; fun_prop

theorem jet_strip {S : Set E} {a b : ℝ} {Z : ℝ → BendData E}
    (hz : ContinuousOn Z (Icc a b)) (h : ∀ t ∈ Icc a b, S ∈ 𝓝 (Z t).1) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, posJet (r,Z t) ∈ S := by
  let f := fun p : ℝ × Icc a b => posJet (p.1,Z p.2)
  have h₀ : Continuous (posJet (E:=E)) := by unfold posJet parab; fun_prop
  have hc : Continuous f := h₀.comp (continuous_fst.prodMk
    ((continuousOn_iff_continuous_restrict.mp hz).comp continuous_snd))
  have hh : {(0:ℝ)} ×ˢ (univ : Set (Icc a b)) ⊆ f ⁻¹' interior S := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    change posJet (0,Z t) ∈ interior S
    unfold posJet
    rw [parab_zero]
    exact mem_interior_iff_mem_nhds.mpr (h _ t.2)
  obtain ⟨U,V,ho,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_interior.preimage hc) hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton _))] with r hr t ht
  exact interior_subset (he (show (r,(⟨t,ht⟩ : Icc a b)) ∈ U ×ˢ V from ⟨hr,hv trivial⟩))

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
   {g : E → Form E} {x : E}

open Asymptotics

variable {N : Type*} [MetricSpace N] {u v w x : ℝ → N} {F G : ℝ → ℝ}

def CostBound (u v : ℝ → N) (F : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), dist (u r) (v r) ≤ F r + ε * r^2

theorem CostBound.endpoints
    (h : ∀ᶠ r in 𝓝 (0:ℝ), dist (w r) (x r) ≤ F r)
    (hu : (fun r => dist (w r) (u r)) =o[𝓝 (0:ℝ)] fun r => r^2)
    (hv : (fun r => dist (x r) (v r)) =o[𝓝 (0:ℝ)] fun r => r^2) :
    CostBound u v F := by
  intro ε hε
  filter_upwards [h,hu.bound (half_pos hε),hv.bound (half_pos hε)] with r hr h₁ h₂
  simp only [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,abs_of_nonneg (sq_nonneg r)] at h₁ h₂
  rw [dist_comm] at h₁
  linarith only [h₁,h₂,hr,dist_triangle (u r) (w r) (v r),dist_triangle (w r) (x r) (v r)]

theorem CostBound.join (h : CostBound u v F) (k : CostBound v w G) :
    CostBound u w (fun r => F r + G r) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with r hr hr'
  linarith only [hr,hr',dist_triangle (u r) (v r) (w r)]

theorem CostBound.nonnegative {q l : ℝ}
    (h : CostBound u v F) (he : ∀ t, dist (u t) (v t) = l) (hj : HasActionJet F l q) :
    0 ≤ q := by
  by_contra! hq
  let ε := -q/4
  have hε : 0 < ε := by unfold ε; linarith
  let g := fun t : ℝ => ε * t^2
  have hg (t : ℝ) : HasDerivAt g (ε*(2*t)) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      (((hasDerivAt_id' t).pow 2).const_mul ε)
  have hk : HasActionJet g 0 (2*ε) := by
    refine ⟨by simp [g],Eventually.of_forall fun t => (hg t).differentiableAt,?_⟩
    rw [show deriv g = _ from funext fun t => (hg t).deriv]
    convert (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul ε) using 1
    ring
  have ht := hj.add hk
  have hl : IsLocalMin (fun r => F r + g r) 0 := by
    filter_upwards [h ε hε] with r hr
    change F 0 + g 0 ≤ _
    rw [hj.1,hk.1,add_zero,← he r]
    exact hr
  have hp := minimum_second hl ht.2.1 ht.2.2
  unfold ε at hp
  linarith

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 460000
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
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

variable (d : ChordJacobi γ L) {p : M}
open Asymptotics

def trial (p : M) (t : ℝ) (u : Coeff 3) (r : ℝ) :=
  (extChartAt I4 p).symm (bendPoint I4 p (γ t) (d.components p t u) r)

def marker (t : ℝ) (u : Coeff 3) := d.trial (γ t) t u

theorem fixed (r : ℝ) : d.marker t 0 r = γ t := by
  have hz : d.components (γ t) t 0 = 0 := by simp [components,alongChart,ChordFrame.lift]
  simp only [marker,trial,hz,bendPoint,map_zero,neg_zero,
    parab,smul_zero,add_zero,(extChartAt I4 (γ t)).left_inv (mem_extChartAt_source _)]

theorem patch_trial (P : Patch γ a b) (ht : t ∈ Icc a b) (X : Radial.Field 3) (r : ℝ) :
    d.trial P.p t (X.y t) r = (extChartAt I4 P.p).symm (posJet (r,d.coefficients P X t)) := by
  have hm : extChartAt I4 P.p (γ t) ∈ range I4 := mem_range_self _
  unfold trial bendPoint
  rw [gamma_extension P.eq (I4).uniqueDiffOn hm (P.point t ht).2.1]
  rfl

variable [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M]
local instance seamRegTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem trial_error (hp : γ t ∈ (extChartAt I4 p).source) (ht : t ∈ Ioo 0 L) (u : Coeff 3) :
    (fun r => dist (d.trial p t u r) (d.marker t u r)) =o[𝓝 (0:ℝ)] fun r => r^2 := by
  have he : d.components (γ t) t u =
      tangentCoordChange I4 p (γ t) (γ t) (d.components p t u) :=
    chart_components hp (mem_extChartAt_source _) (fun s => d.lift s u)
  unfold marker trial
  rw [he]
  haveI : IsContinuousRiemannianBundle (Space 4) (fun x : M => TangentSpace I4 x) := by
    obtain ⟨g,hg,hi⟩ := (inferInstance : IsContMDiffRiemannianBundle I4 3 (Space 4)
      (fun y : M => TangentSpace I4 y)).exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  exact metric_seam hp (d.inside ht) _

end ChordJacobi
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 550000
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

namespace ChordJacobi
local instance boundMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 3)

theorem piece_distance (hc : (height4.boundaryForm M).lower 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    ∀ᶠ r in 𝓝 (0:ℝ), dist (d.trial P.p a (X.y a) r) (d.trial P.p b (X.y b) r) ≤
      d.cost P X r := by
  let Z := d.coefficients P X
  have hz : ContinuousOn Z (Icc a b) := d.coefficients_cont P X hc ha.le hb.le
  let S := (extChartAt I4 P.p).target ∩ {x | P.G x = metricIn I4 P.p x}
  have hu (t) (ht : t ∈ Icc a b) : S ∈ 𝓝 (Z t).1 := by
    obtain ⟨hp,_,he⟩ := P.point t ht
    have h₁ : range I4 ∈ 𝓝 (extChartAt I4 P.p (γ t)) :=
      mem_interior_iff_mem_nhds.mp
        (interior_chart hp (d.inside ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩))
    have h₂ := extChartAt_target_mem_nhdsWithin' hp
    rw [nhdsWithin_eq_nhds.mpr h₁] at h₂
    refine inter_mem h₂ ?_
    filter_upwards [he,h₁] with y hy hy'
    exact hy.trans (P.eq hy')
  obtain ⟨D,hD⟩ := make_density (action_smooth P.smooth) hab hz
  filter_upwards [jet_strip hz hu] with r hr
  let z := fun t => posJet (r,Z t)
  let v := fun t => velJet (r,Z t)
  have hv : ContinuousOn v (Icc a b) := vel_cont.comp_continuousOn (continuousOn_const.prodMk hz)
  have he : d.cost P X r = ∫ s in a..b, D.value r s :=
    intervalIntegral.integral_congr (fun t ht => (hD t (by rwa [uIcc_of_le hab] at ht) r).symm)
  rw [he,d.patch_trial P (left_mem_Icc.mpr hab),d.patch_trial P (right_mem_Icc.mpr hab)]
  refine patch_bound (I:=I4) (p:=P.p) (z:=z) hab (D.c₀ r) hv ?_
    (fun t ht => (hr t ht).1) ?_
  · intro t ht
    obtain ⟨hp,hg,_⟩ := P.point t ht
    have hs := Icc_subset_Icc ha.le hb.le
    exact (d.density_velocity hc (hs ht) hp P.eq hg X r).mono hs
  · intro t ht
    rw [hD t ht r]
    exact congrArg (fun G : Form (Space 4) => (1 + G (v t) (v t))/2) (hr t ht).2

end ChordJacobi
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

namespace ChordJacobi
local instance middleMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b s : ℝ}

theorem Chain.compare (hc : (height4.boundaryForm M).lower 1)
    {X : Radial.Field 3} {F : ℝ → ℝ} (h : d.Chain X a b F) (ha : 0 < a) (hb : b < L) :
    CostBound (d.marker a (X.y a)) (d.marker b (X.y b)) F := by
  induction h with
  | piece _ hab _ P =>
    exact CostBound.endpoints (d.piece_distance P X hc ha hab hb)
      (d.trial_error (P.point _ (left_mem_Icc.mpr hab)).1 ⟨ha,hab.trans_lt hb⟩ _)
      (d.trial_error (P.point _ (right_mem_Icc.mpr hab)).1 ⟨ha.trans_le hab,hb⟩ _)
  | append _ h₁ h₂ _ _ _ hf hg =>
    exact (hf ha (h₂.trans_lt hb)).join (hg (ha.trans_le h₁) hb)

theorem interior_index (hc : (height4.boundaryForm M).lower 1)
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (hb : b < L) (X Y : Radial.Field 3)
    (hx : X.y a = 0) (hy : Y.y b = 0) (hs : X.y s = Y.y s) :
    0 ≤ d.v.index a s X X + d.v.index s b Y Y := by
  obtain ⟨F,hF,hf⟩ := d.second_integral hc ha.le has (hsb.trans hb.le) X
  obtain ⟨G,hG,hg⟩ := d.second_integral hc (ha.le.trans has) hsb hb.le Y
  have h₁ := Chain.compare d hc hF ha (hsb.trans_lt hb)
  have h₂ := Chain.compare d hc hG (ha.trans_le has) hb
  rw [hs,hx] at h₁
  rw [hy] at h₂
  apply (h₁.join h₂).nonnegative _ (hf.add hg)
  intro r
  rw [d.fixed,d.fixed,d.unit _ ⟨ha.le,has.trans (hsb.trans hb.le)⟩ _
    ⟨(ha.le.trans has).trans hsb,hb.le⟩]
  rw [abs_of_nonpos (sub_nonpos.mpr (has.trans hsb))]
  ring

end ChordJacobi
end BoundaryArea.Four
end
