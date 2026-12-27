import BoundaryArea.BeamModel

/-! 初始等式、换图和沿开弦的继续。 -/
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

local instance comparisonTwoM1 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 4) p} {z : Space 4}
    (d : ChordJacobi (beam F z) L)
    {B : Space 4 → Space 4}
local notation "σ" => beam F z
variable (v : Space 4) (b : ℝ) (w : Coeff 3)

def rawColumn (F : Flow (Space 4) p) (z : Space 4) (q : M) (v : Space 4) (s : ℝ) :=
  fderiv ℝ (extChartAt I4 q ∘ F.F) (s • z) (s • v)

def agreesAt (s : ℝ) : Prop :=
  ∀ q : M, σ s ∈ (extChartAt I4 q).source →
    rawColumn F z q v s = d.combined q b w s

omit [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
omit [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem column_chart {q : M} (hq : σ t ∈ (extChartAt I4 q).source)
    (ho : F.D ∈ 𝓝 (t • z)) (hd : DifferentiableAt ℝ (extChartAt I4 (σ t) ∘ F.F) (t • z)) :
    HasFDerivAt (extChartAt I4 q ∘ F.F)
      ((tangentCoordChange I4 (σ t) q (σ t)).comp
        (fderiv ℝ (extChartAt I4 (σ t) ∘ F.F) (t • z))) (t • z) := by
  have hT : F.T ∈ 𝓝 (t • z) := mem_of_superset ho fun _ hh => hh.1
  have hc := (F.cont _ (mem_of_mem_nhds hT)).continuousAt hT
  have hp : σ t ∈ (extChartAt I4 (σ t)).source := mem_extChartAt_source _
  have h := hasFDerivWithinAt_tangentCoordChange ⟨hp,hq⟩
  apply (h.comp_hasFDerivAt (t:=range I4) (t • z) hd.hasFDerivAt
    (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds' hp)] with u hu
  simp only [Function.comp_apply,(extChartAt I4 (σ t)).left_inv hu]

omit [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
theorem switch_column {q : M} (hq : σ t ∈ (extChartAt I4 q).source)
    (ho : F.D ∈ 𝓝 (t • z)) (hd : DifferentiableAt ℝ (extChartAt I4 (σ t) ∘ F.F) (t • z))
    (he : rawColumn F z q v t = d.combined q b w t) : d.agreesAt v b w t := by
  have hT : F.T ∈ 𝓝 (t • z) := mem_of_superset ho fun _ hh => hh.1
  have hc := (F.cont _ (mem_of_mem_nhds hT)).continuousAt hT
  intro y hy
  have h₁ := (column_chart hq ho hd).differentiableAt
  have hk := hasFDerivWithinAt_tangentCoordChange ⟨hq,hy⟩
  have hh : HasFDerivAt (extChartAt I4 y ∘ F.F)
      ((tangentCoordChange I4 q y (σ t)).comp
        (fderiv ℝ (extChartAt I4 q ∘ F.F) (t • z))) (t • z) := by
    apply (hk.comp_hasFDerivAt (t:=range I4) (t • z) h₁.hasFDerivAt
      (Eventually.of_forall fun _ => mem_range_self _)).congr_of_eventuallyEq
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)] with u hu
    simp only [Function.comp_apply,(extChartAt I4 q).left_inv hu]
  unfold rawColumn at he ⊢
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,he]
  rw [combined,combined,map_add,map_smul,chart_components hq hy (d.vec 0),
    chart_components hq hy (d.field w)]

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM2 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 4) p} {z : Space 4}
    (d : ChordJacobi (beam F z) L)
    {B : Space 4 → Space 4}
local notation "σ" => beam F z
variable (v : Space 4) (b : ℝ) (w : Coeff 3)

theorem two_systems (h : Seed I4 F B) (hs : ShortCharts ((I4).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (ht : t ∈ Icc 0 L) (q : M) (hq : σ t ∈ (extChartAt I4 q).source)
    {g : Space 4 → Form (Space 4)} (he : EqOn g (metricIn I4 q) (range I4))
    (hg : MetricAt g (extChartAt I4 q (σ t)))
    (h3 : ContDiffAt ℝ 3 g (extChartAt I4 q (σ t))) :
    let x := extChartAt I4 q ∘ σ
    let Y := rawColumn F z q v
    ∀ᶠ s in 𝓝[Ioo 0 L] t, σ s ∈ (extChartAt I4 q).source ∧
      JacobiSystem g x (deriv x) Y (covRate g x (deriv x) Y) s ∧
      JacobiSystem g x (deriv x) (d.combined q b w) (d.combinedRate q b w) s := by
  have hc := (d.unit.cont t ht).mono Ioo_subset_Icc_self
  have hx := (continuousAt_extChartAt' hq).comp_continuousWithinAt hc
  filter_upwards [self_mem_nhdsWithin,hc.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq),
    hx.eventually hg.eventually,hx.eventually (h3.eventually (by norm_num))] with s hu hp hm hd
  obtain ⟨r,hr,hr'⟩ := exists_between hu.2
  have hr₀ := hu.1.trans hr
  have hY := h.jacobi_system hs hn (ho r ⟨hr₀,hr'⟩) ⟨hu.1,hr⟩ hp he hm hd v
  exact ⟨hp,JacobiSystem.canonical hY,d.combined_system hu hp he hm b w⟩

omit [IsRiemannianManifold I4 M] [IsContMDiffRiemannianBundle I4 3 (Space 4)
    (fun y : M => TangentSpace I4 y)] in
theorem eq_chart (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I4 (σ s) ∘ F.F) (s • z))
    (ht : t ∈ Icc 0 L) (q : M) (hq : σ t ∈ (extChartAt I4 q).source)
    (h : rawColumn F z q v =ᶠ[𝓝[>] t] d.combined q b w) (hlt : t < L) :
    ∀ᶠ s in 𝓝[>] t, d.agreesAt v b w s := by
  have hc := (d.unit.cont t ht).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hq)
  filter_upwards [Ioo_mem_nhdsGT hlt,h,mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hc))] with s hs he hm
  have h' : s ∈ Ioo 0 L := ⟨ht.1.trans_lt hs.1,hs.2⟩
  exact d.switch_column v b w (hm (Ioo_subset_Icc_self h')) (ho s h') (hd s h') he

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM3 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 4) p} {z : Space 4}
    (d : ChordJacobi (beam F z) L)
    {B : Space 4 → Space 4}
local notation "σ" => beam F z
variable (v : Space 4) (b : ℝ) (w : Coeff 3)

theorem first_equal (h : Seed I4 F B) (hs : ShortCharts ((I4).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I4 (σ s) ∘ F.F) (s • z))
    {A : Space 4 →L[ℝ] Space 4} (hA : HasFDerivAt B A 0)
    (hR : d.combinedRate p b w 0 = A v) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), d.agreesAt v b w s := by
  have h₀ : σ 0 = p := by simp only [beam,zero_smul,F.origin]
  have hp : σ 0 ∈ (extChartAt I4 p).source := by rw [h₀]; exact mem_extChartAt_source _
  have ht := left_mem_Icc.mpr d.length.le
  obtain ⟨g,he,hg,h₃⟩ := metric_germ_four p
  have hg' : MetricAt g (extChartAt I4 p (σ 0)) := by rw [h₀]; exact hg
  have h₃' : ContDiffAt ℝ 3 g (extChartAt I4 p (σ 0)) := by rw [h₀]; exact h₃
  have hf : 𝓝[>] (0:ℝ) ≤ 𝓝[Ioo 0 L] (0:ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT d.length))
  have hc : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 L] (0:ℝ) := hf.trans (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hh := (d.two_systems v b w h hs hn ho ht p hp he hg' h₃').filter_mono hf
  let x := extChartAt I4 p ∘ σ
  have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (x 0)) :=
    (continuousAt_extChartAt' hp).tendsto.comp ((d.unit.cont 0 ht).tendsto.mono_left hc)
  have hv : Tendsto (deriv x) (𝓝[>] (0:ℝ)) (𝓝 (alongChart I4 σ p (d.vec 0) 0)) := by
    apply ((d.parallel 0 _ ht p hp).continuousWithinAt.tendsto.mono_left hc).congr'
    filter_upwards [Ioo_mem_nhdsGT d.length,hh] with s hu hu'
    exact d.vec_velocity hu hu'.1
  have hY := h.first_variation (z:=z) hA
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT d.length)).mono ho) v
  obtain ⟨hy,hz⟩ := rate_limit (Y:=rawColumn F z p v) hg' hx hv hY.2.2
  obtain ⟨hw,hu⟩ := d.combined_cont p hp ht b w
  have hw' : d.combined p b w 0 = 0 := by simp [combined,alongChart,(d.initial w).1]
  have hw₀ := hw.tendsto.mono_left hc
  have hu₀ := hu.tendsto.mono_left hc
  rw [hw'] at hw₀
  rw [hR] at hu₀
  exact d.eq_chart v b w ho hd ht p hp
    (JacobiSystem.right_unique hg' hx hv hy hz hw₀ hu₀
      (hh.mono fun _ h' => h'.2.1) (hh.mono fun _ h' => h'.2.2)) d.length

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



variable {γ : ℝ → M} {L t : ℝ}

local instance comparisonTwoM4 : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable [IsRiemannianManifold I4 M]
namespace ChordJacobi
variable {p : M} {F : Flow (Space 4) p} {z : Space 4}
    (d : ChordJacobi (beam F z) L)
    {B : Space 4 → Space 4}
local notation "σ" => beam F z
variable (v : Space 4) (b : ℝ) (w : Coeff 3)

theorem along_equal (h : Seed I4 F B) (hs : ShortCharts ((I4).interior M))
    (hn : z ≠ 0) (ho : ∀ s ∈ Ioo 0 L, F.D ∈ 𝓝 (s • z))
    (hd : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ (extChartAt I4 (σ s) ∘ F.F) (s • z))
    (ht : t ∈ Ioo 0 L) (hL : ∀ᶠ s in 𝓝[<] t, d.agreesAt v b w s) :
    d.agreesAt v b w t ∧ ∀ᶠ s in 𝓝[>] t, d.agreesAt v b w s := by
  let q := σ t
  have hq : σ t ∈ (extChartAt I4 q).source := mem_extChartAt_source _
  obtain ⟨g,he,hg,h₃⟩ := metric_germ_four q
  have ht' := Ioo_subset_Icc_self ht
  have hh := d.two_systems v b w h hs hn ho ht' q hq he hg h₃
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at hh
  have hx := (segment_geodesic d.unit ht d.inside).2.2.2
  have hv : ContinuousAt (deriv (extChartAt I4 q ∘ σ)) t :=
    (hx.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.clm_apply
      (continuousAt_const (y:=(1:ℝ)))
  have h₁ : rawColumn F z q v =ᶠ[𝓝[<] t] d.combined q b w := by
    filter_upwards [hL,hh.filter_mono nhdsWithin_le_nhds] with s hs' hm
    exact hs' q hm.1
  obtain ⟨h₂,h₄⟩ := JacobiSystem.continue_right hg hx.continuousAt hv
    (hh.mono fun _ h' => h'.2.1) (hh.mono fun _ h' => h'.2.2) h₁
  exact ⟨d.switch_column v b w hq (ho t ht) (hd t ht) h₂,
    d.eq_chart v b w ho hd ht' q hq h₄ ht.2⟩

end ChordJacobi
end BoundaryArea.Four
end
