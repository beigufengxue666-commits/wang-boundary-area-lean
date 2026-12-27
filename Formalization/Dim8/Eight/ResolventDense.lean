import Eight.ChartMass
import Eight.Mirror
import Eight.Resolvent

/-! 移位 Neumann 拉普拉斯的像对于充分大的正参数在 L² 中稠密。 -/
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
local instance core75Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

omit [IsRiemannianManifold I8 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem local_potential (hk : IsCompact K) (ht : K ∩ S ⊆ (φ p).target)
    (hg : EqOn g (metricIn I8 p) S) (hm : ∀ z ∈ K, MetricAt g z)
    (hf : ∀ z ∉ K, f z = 0) (ha : ∀ z ∈ K, Flat.Cut g f z) (L : ℝ) :
    ∃ u : Potential M, Homogeneous hc u ∧
      (∀ x ∈ (I8).interior M, x ∉ island p K → residual L u x = 0) ∧
      ∀ x ∈ (I8).interior M, x ∈ island p K →
        residual L u x = L*f (φ p x) - ell g f (φ p x) := by
  have h₁ : ∀ z ∈ K, ContDiffAt ℝ 3 f z := fun z hz => (ha z hz).1
  obtain ⟨v,hv⟩ := extend_potential (paste_reg hk ht hf h₁)
  have h₂ {y : M} (hy : y ∈ island p K) : Covers v p y g f :=
    paste_cover ht hg hm h₁ hv hy
  have h₃ {y : M} (hy : y ∉ island p K) : v.val =ᶠ[𝓝 y] fun _ => 0 :=
    hv.symm ▸ paste_zero hk ht hf hy
  refine ⟨v,hom_of_pointwise hc ?_,?_,?_⟩
  · intro b
    by_cases hx : (b:M) ∈ island p K
    · exact wall_vanish hc (h₂ hx) (ha _ (island_chart ht hx).2)
    exact wall_off hc (h₃ hx)
  · intro x hi hx
    rw [residual,(h₃ hx).eq_of_nhds,lap_off (h₃ hx) hi,mul_zero,sub_zero]
  intro x hi hx
  have he : lap v.val x = ell g f (φ p x) := (h₂ hx).div_move (covers_inside v hi)
  rw [residual,he,chart_val (h₂ hx)]


theorem local_pair {y : Sq (physical M)} (hy : y ∈ (graph hc L)ᗮ) (hu : Homogeneous hc u)
    (hU : MeasurableSet U)
    (h₀ : ∀ x ∈ (I8).interior M, x ∉ U → residual L u x = 0) :
    Integrable (fun x => y x*residual L u x) ((physical M).restrict U) ∧
    (∫ x in U, y x*residual L u x ∂physical M) = 0 := by
  obtain ⟨hi,h⟩ := pair_zero hc hy u hu
  refine ⟨hi.restrict,?_⟩
  rw [← integral_indicator hU]
  refine (integral_congr_ae ?_).trans h
  filter_upwards [physical_inside (M:=M)] with x hx
  by_cases ht : x ∈ U
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht,h₀ x hx ht,mul_zero]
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
local instance core77Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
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



variable {a : E → ℝ} {R : E → E} {D : E ≃L[ℝ] E} {r : ℝ}
theorem chart_probes (hr : 0 < r)
    (hp : U ⊆ (φ p).source ∩ (I8).interior M) (hU : MeasurableSet U)
    (ht : tsupport a ∩ S ⊆ (φ p).target)
    (hs : island p (tsupport a) ∩ (I8).interior M ⊆ U)
    (hk : HasCompactSupport a) (hg : EqOn g (metricIn I8 p) S)
    (ha : ∀ z ∈ tsupport a, Flat.Cut g a z)
    (hn : ∀ z ∈ tsupport a, Mirror g R z)
    (h₁ : ∀ z ∈ tsupport a, Flat.Main g D (tol r) z)
    (h₂ : ∀ z ∈ tsupport a, Flat.Main g (D ∘ R) (tol r) z)
    (s : ℝ) (hs' : 0 < s) :
    ∀ᶠ L in atTop, ∀ y ∈ (graph hc L)ᗮ,
    Probes ((physical M).restrict U) (D ∘ φ p) ((D ∘ R) ∘ φ p) coord.e r L s (paste p a) y := by
  have he : 0 < tol r := by unfold tol; positivity
  filter_upwards [twins_error he hs' hk ha h₁ h₂] with L hL
  intro y hy f hf
  have hf₀ (z) (hz : z ∉ tsupport a) : twins a D R f z = 0 := by
    simp only [twins,probe,image_eq_zero_of_notMem_tsupport hz,zero_mul,add_zero]
  have hf₁ (z) (hz : z ∈ tsupport a) : Flat.Cut g (twins a D R f) z :=
    twins_cut (hn z hz) (ha z hz) D hf
  obtain ⟨v,hv,h₀,hv'⟩ := local_potential hc hk.isCompact ht hg (fun z hz => (h₁ z hz).1) hf₀ hf₁ L
  obtain ⟨hi,hz⟩ := local_pair hc hy hv hU (fun x hx h => h₀ x hx (fun t => h (hs ⟨t,hx⟩)))
  refine ⟨residual L v,hi,hz,?_⟩
  filter_upwards [ae_restrict_mem hU] with x hx
  have h := hp hx
  rw [paste,indicator_of_mem h.1]
  simp only [Function.comp_apply]
  by_cases hb : x ∈ island p (tsupport a)
  · rw [hv' x h.2 hb]
    exact hL _ (island_chart ht hb).2 f hf
  have ht' : φ p x ∉ tsupport a :=
    fun H => hb ⟨_,⟨H,mem_range_self _⟩,(φ p).left_inv h.1⟩
  rw [h₀ x h.2 hb,image_eq_zero_of_notMem_tsupport ht',zero_mul,sub_zero,abs_zero]
  unfold rad
  positivity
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

namespace Body
open Neumann Problem Fermi
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p x : M} {K : Set E} {f : E → ℝ}

theorem interior_open : IsOpen ((I8).interior M) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h := isOpen_interior.mem_nhds (interior_chart (mem_extChartAt_source x) hx)
  filter_upwards [(continuousAt_extChartAt (I:=I8) x).preimage_mem_nhds h,
    (isOpen_extChartAt_source (I:=I8) x).mem_nhds (mem_extChartAt_source _)] with y hy hs
  exact chart_interior hs hy

theorem high (hx : x ∈ (φ p).source) (hi : x ∈ (I8).interior M) :
    0 < height8.h (φ p x) := by
  have he := interior_chart hx hi
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at he
  exact he

theorem wall_split {U : Set M} {g : E → Form E} {R : E → E} (D : E ≃L[ℝ] E)
    (hs : U ⊆ (φ p).source)
    (hr : ∀ t ∈ U, Flat.Mirror g R (φ p t)) :
    Disjoint ((D ∘ φ p) '' (U ∩ (I8).interior M))
      (((D ∘ R) ∘ φ p) '' (U ∩ (I8).interior M)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hv : R (φ p y) = φ p x := D.injective he
  have h := (hr _ hy.1).2.1
  rw [hv] at h
  linarith [high (hs hx.1) hx.2,high (hs hy.1) hy.2]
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
local instance core80Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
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

include hc in
theorem choose_patch {D : E ≃L[ℝ] E} {R : E → E}
    (hg : MetricAt g (φ p p)) (he : EqOn g (metricIn I8 p) S)
    (hr : ∀ᶠ z in 𝓝 (φ p p), Mirror g R z)
    (h₁ : Normalized g D (φ p p)) (h₂ : Normalized g (D ∘ R) (φ p p)) :
    ∃ (U : Set M) (r : ℝ≥0), IsOpen U ∧ p ∈ U ∧ U ⊆ (φ p).source ∧ 0 < r ∧
      let ν := (physical M).restrict (U ∩ (I8).interior M)
      Pull ν (D ∘ φ p) r ∧ Pull ν ((D ∘ R) ∘ φ p) r ∧
      Lift ν (D ∘ φ p) ((D ∘ R) ∘ φ p) r := by
  obtain ⟨c,A,hc',ha,hb,h⟩ := chart_compare hc hg he
  obtain ⟨d,V,hd,hv,hv₁,hv₂,hv₃⟩ :=
    smooth_compare D.contDiff.contDiffAt (h₁.inj hg)
  have hj : ContDiffAt ℝ 3 (D ∘ R) (φ p p) :=
    D.contDiff.contDiffAt.comp _ hr.self_of_nhds.1
  obtain ⟨e,W,_,hw,hw₁,_,hw₃⟩ := smooth_compare hj (h₂.inj hg)
  have hf := (continuousAt_extChartAt (I:=I8) p).tendsto
  have hs : ∀ᶠ x in 𝓝 p, x ∈ A ∧ φ p x ∈ V ∧ φ p x ∈ W ∧ Mirror g R (φ p x) :=
    (eventually_mem_set.mpr ha).and ((hf.eventually (eventually_mem_set.mpr hv)).and
      ((hf.eventually (eventually_mem_set.mpr hw)).and (hf.eventually hr)))
  obtain ⟨U,hu,hu₁,hu₂⟩ := _root_.mem_nhds_iff.mp hs
  have hh (x) (hx : x ∈ U) : x ∈ A ∧ φ p x ∈ V ∧ φ p x ∈ W ∧ Mirror g R (φ p x) := hu hx
  have ht : U ⊆ (φ p).source := fun x hx => hb (hh x hx).1
  let T := U ∩ (I8).interior M
  have ht' : T ⊆ (φ p).source := inter_subset_left.trans ht
  have hm : MeasurableSet T := (hu₁.inter interior_open).measurableSet
  have hT : Compare (physical M) T (φ p) c :=
    h.mono (fun x hx => ⟨(hh x hx.1).1,hx.2⟩) le_rfl
  have hj₁ : ContinuousOn (φ p) T :=
    fun x hx => (continuousAt_extChartAt' (ht' hx)).continuousWithinAt
  have hj₂ : InjOn (φ p) T := (φ p).injOn.mono ht'
  have m₁ : MapsTo (φ p) T V := fun x hx => (hh x hx.1).2.1
  have m₂ : MapsTo (φ p) T W := fun x hx => (hh x hx.1).2.2.1
  have hC := hT.comp hv₃ hj₁ hj₂ m₁
  have hD := hT.comp hw₃ hj₁ hj₂ m₂
  let r := max (c*d) (c*e)
  refine ⟨U,r,hu₁,hu₂,ht,lt_of_lt_of_le (mul_pos hc' hd) (le_max_left _ _),?_⟩
  exact (hC.mono Subset.rfl (le_max_left _ _)).both
    (hD.mono Subset.rfl (le_max_right _ _)) hm (hv₁.comp hj₁ m₁) (hw₁.comp hj₁ m₂)
    (hv₂.comp hj₂ m₁) (wall_split D ht (fun x hx => (hh x hx).2.2.2))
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
local instance core82Two : IsContMDiffRiemannianBundle I8 2 (Space 8)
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
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem near_patch {V : Set E} (hv : V ∈ 𝓝 (φ p p)) (hU : U ∈ 𝓝 p) :
    ∃ T ∈ 𝓝 (φ p p), T ⊆ V ∧ T ∩ S ⊆ (φ p).target ∧ island p T ⊆ U := by
  have ht : Tendsto (φ p).symm (𝓝[S] (φ p p)) (𝓝 p) :=
    (map_extChartAt_symm_nhdsWithin_range' (mem_extChartAt_source p)).le
  obtain ⟨T,hT,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I:=I8) p) (ht hU))
  refine ⟨T ∩ V,inter_mem hT hv,inter_subset_right,?_,?_⟩
  · exact fun _ hz => (h ⟨hz.1.1,hz.2⟩).1
  rintro x ⟨z,hz,rfl⟩
  exact (h ⟨hz.1.1,hz.2⟩).2


theorem here (p : M) : Local (graph hc) p := by
  obtain ⟨g,he,hg,hs⟩ := metric_germ_six p
  obtain ⟨L,hL⟩ := normalized p
  have hh (v w : E) : g (φ p p) (L v) (L w) = inner ℝ v w := by
    rw [he (show φ p p ∈ S from mem_range_self _),hL]
  obtain ⟨R,hR,h₁,h₂⟩ := pair_normalized hg hs L hh
  obtain ⟨U,r,hu,hp,hU,hr,hf,hg',hl⟩ := choose_patch hc hg he hR h₁ h₂
  have hp' : 0 < (r:ℝ) := hr
  have hm : 0 < tol r := by unfold tol; positivity
  have h₃ := main_near hg L.symm.contDiff.contDiffAt h₁ hm
  have h₄ := main_near hg (L.symm.contDiff.contDiffAt.comp _ hR.self_of_nhds.1) h₂ hm
  obtain ⟨T,hT,hT',ht,ht'⟩ := near_patch (hR.and (h₃.and h₄)) (hu.mem_nhds hp)
  obtain ⟨a,ha,hk,ha₀,ha₁,ha₂⟩ := get_cut hT hR
  have htt : tsupport a ∩ S ⊆ (φ p).target := fun _ hz => ht ⟨hk hz.1,hz.2⟩
  have hti : island p (tsupport a) ⊆ U := by
    rintro x ⟨z,hz,rfl⟩;exact ht' ⟨z,⟨hk hz.1,hz.2⟩,rfl⟩
  have hs' : ContMDiff I8 𝓘(ℝ,ℝ) 3 (paste p a) := paste_reg ha.isCompact htt
    (fun _ h => image_eq_zero_of_notMem_tsupport h) (fun _ h => (ha₂ _ h).1)
  have hx : ∀ᶠ x in 𝓝 p, x ∈ U ∧ paste p a x = 1 := by
    filter_upwards [hu.mem_nhds hp,(continuousAt_extChartAt (I:=I8) p).eventually ha₁]
      with x hx hy
    exact ⟨hx,(indicator_of_mem (hU hx) _).trans hy⟩
  obtain ⟨A,hA,hA₁,hA₂⟩ := _root_.mem_nhds_iff.mp hx
  refine local_of_probes (W:=coord.e) hA₁ hA₂ (hu.inter interior_open).measurableSet
    hs'.continuous.measurable ?_ ?_ hp' hf hg' hl (chart_probes hc hp'
      (fun x hx => ⟨hU hx.1,hx.2⟩) (hu.inter interior_open).measurableSet htt
      (fun t ht => ⟨hti ht.1,ht.2⟩) ha he ha₂ (fun z hz => (hT' (hk hz)).1)
      (fun z hz => (hT' (hk hz)).2.1) (fun z hz => (hT' (hk hz)).2.2))
  · intro x
    by_cases h : x ∈ (φ p).source
    · rw [paste,indicator_of_mem h];exact ha₀ _
    rw [paste,indicator_of_notMem h,abs_zero];norm_num
  filter_upwards [physical_inside (M:=M)] with x hx h
  exact ⟨⟨(hA h).1,hx⟩,(hA h).2⟩

theorem resolvent_dense :
    ∀ᶠ L in atTop, ∀ y : Sq (physical M), y ∈ closure (graph hc L : Set (Sq (physical M))) :=
  compact_dense (graph hc) (here hc)
end Body


end BoundaryArea.Eight
end
