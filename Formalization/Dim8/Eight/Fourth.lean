import Eight.Green

/-! 四阶光滑函数的任意外法向数据有三阶光滑延拓。 -/
attribute [local irreducible] Matrix.detRowAlternating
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
local instance traceFourTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {a : M → ℝ} {X : E → E}

open Fermi
variable (hc : (height8.boundaryForm M).lower 1) [IsManifold I8 ∞ M]

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem rep_four (ha : ContMDiff I8 𝓘(ℝ,ℝ) 4 a) (p : M) :
    ContDiffWithinAt ℝ 4 (rep a p) S (φ p p) := by
  have hm := (φ p).map_source (mem_extChartAt_source (I:=I8) p)
  have h := contMDiffWithinAt_extChartAt_symm_range (n:=4) p hm
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp ((ha _).comp_contMDiffWithinAt _ h)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)] [IsManifold I8 3 M] in
theorem wall_four (ha : ContMDiff I8 𝓘(ℝ,ℝ) 4 a) (x : (I8).boundary M) :
    ∃ f : E → ℝ, ContDiffAt ℝ 4 f (φ (x:M) x) ∧ EqOn f (rep a (x:M)) S := by
  obtain ⟨c,w,hc',hw⟩ := Wall.weights 4
  let b := EuclideanSpace.single (0:Fin 8) (1:ℝ)
  have hb : height8.h b = 1 := by
    change EuclideanSpace.single (0:Fin 8) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  refine ⟨Wall.prolong height8.h b c w (rep a (x:M)),?_,?_⟩
  · have hd : ContDiffWithinAt ℝ (↑(4:ℕ)) (rep a (x:M)) S (φ (x:M) x) := by
      simpa using rep_four ha (x:M)
    have h₀ := (I8).uniqueDiffOn
    rw [height8.model] at hd h₀
    simpa using Wall.prolong_smooth h₀ (fun i => (hc' i).le) hb (height8.zero_height x) hw hd
  intro y hy
  rw [height8.model] at hy
  exact Wall.inside b c w _ hy

theorem datum_germ (hu : ContMDiff I8 𝓘(ℝ,ℝ) 4 u.val) (x : (I8).boundary M) :
    ∃ d : E → ℝ, ContDiffAt ℝ 3 d (φ (x:M) x) ∧
      ∀ᶠ y in 𝓝 (x:M), ∀ hy : y ∈ (I8).boundary M,
        d (φ (x:M) y) = normalAt hc u ⟨y,hy⟩ := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) E
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  obtain ⟨f,hf,hfe⟩ := wall_four hu x
  let z := φ (x:M) x
  have hg' : ContDiffAt ℝ 3 g z := by simpa using hg
  have h : Covers u (x:M) (x:M) g f :=
    ⟨mem_extChartAt_source _,he,hm,hf.of_le (by norm_num),hfe.eventuallyEq_of_mem self_mem_nhdsWithin⟩
  let d := fun t => g t (outer g height8.h t) (grad g f t)
  obtain ⟨e,he'⟩ := hm.pos.equiv
  have ha : ContDiffAt ℝ 3 ContinuousLinearMap.inverse (g z) := by
    change g z = _ at he'
    rw [he']
    exact contDiffAt_map_inverse e
  have hi := ha.comp z hg'
  have hN : ContDiffAt ℝ 3 (outer g height8.h) z :=
    ((scale_smooth hm.pos hg').smul (hi.clm_apply contDiffAt_const)).neg
  have hX : ContDiffAt ℝ 3 (grad g f) z :=
    hi.clm_apply (hf.fderiv_right (m:=3) (by norm_num))
  refine ⟨d,(hg'.clm_apply hN).clm_apply hX,?_⟩
  filter_upwards [h.near] with y hy
  intro hby
  let b : (I8).boundary M := ⟨y,hby⟩
  have k := covers_wall hc u b
  have j : Covers u (x:M) (b:M) g f := hy
  change d (φ (x:M) b) = wallG hc b (φ (b:M) b) _ _
  rw [j.outer_move k,j.grad_move k,← j.pair k]

omit [IsManifold I8 ∞ M] in
theorem normal_of_pointwise {F : M → ℝ}
    (he : ∀ x : (I8).boundary M, F x = normalAt hc u x) : Prescribed hc u F 0 := by
  intro b
  have h := covers_wall hc u b
  let T := φ (b:M)
  let z := T b
  let Z := {w | height8.h w = 0}
  have hs : Z ⊆ S := by
    rw [height8.model]
    exact fun _ hy => (show height8.h _ = 0 from hy).ge
  have ht : Tendsto T.symm (𝓝[S] z) (𝓝 (b:M)) :=
    (map_extChartAt_symm_nhdsWithin_range' h.source).le
  have h₃ := nhdsWithin_mono z hs
  filter_upwards [self_mem_nhdsWithin,(ht.eventually h.near).filter_mono h₃,
    Eventually.filter_mono h₃ (extChartAt_target_mem_nhdsWithin' h.source)] with t hz hy hm
  have h₀ : T.symm t ∈ (I8).boundary M := by
    rw [wall_chart (T.map_target hm),T.right_inv hm]
    exact hz
  let x : (I8).boundary M := ⟨_,h₀⟩
  have j : Covers u (b:M) (x:M) (wallG hc b) (u.ext b) := hy
  have k := covers_wall hc u x
  rw [sub_zero,rep,Function.comp_apply,he x]
  change normal hc u b t = wallG hc x (φ (x:M) x) _ _
  rw [j.outer_move k,j.grad_move k,← j.pair k]
  have hh : φ (b:M) (x:M) = t := T.right_inv hm
  rw [hh]
  rfl

theorem normal_lift [CompactSpace M] (hu : ContMDiff I8 𝓘(ℝ,ℝ) 4 u.val) :
    ∃ F : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 3 F ∧ Prescribed hc u F 0 := by
  let P : (M → ℝ) → Prop := fun a => ∃ b : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 3 b ∧
    ∀ x : (I8).boundary M, b x = a x * normalAt hc u x
  have hL : LocalTest P := by
    intro q
    by_cases hq : q ∈ (I8).boundary M
    · let x : (I8).boundary M := ⟨q,hq⟩
      obtain ⟨d,hd,he⟩ := datum_germ hc hu x
      have hv : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ 3 d (φ q y) :=
        (continuousAt_extChartAt (I:=I8) q).eventually (hd.eventually (by simp))
      refine ⟨{y | (y ∈ (φ q).source ∧ ContDiffAt ℝ 3 d (φ q y)) ∧
        ∀ hy : y ∈ (I8).boundary M, d (φ q y) = normalAt hc u ⟨y,hy⟩},
        Eventually.and (Eventually.and (extChartAt_source_mem_nhds (I:=I8) q) hv) he,?_⟩
      intro a ha hs
      refine ⟨fun y => a y * d (φ q y),?_,?_⟩
      · intro y
        by_cases hy : y ∈ tsupport a
        · obtain ⟨⟨ht,hd'⟩,_⟩ := hs hy
          rw [extChartAt_source] at ht
          exact ((ha.of_le ENat.LEInfty.out) y).mul ((contMDiffAt_iff_contDiffAt.mpr hd').comp y
            (contMDiffAt_extChartAt' (I:=I8) ht))
        apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        exact show a z * d (φ q z) = 0 by rw [show a z = 0 from hz,zero_mul]
      intro y
      change a (y:M) * d (φ q y) = _
      by_cases hy : (y:M) ∈ tsupport a
      · rw [(hs hy).2 y.property]
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
    have hi : q ∈ (I8).interior M := by
      rw [← ModelWithCorners.compl_boundary]
      exact hq
    refine ⟨(I8).interior M,(open_inside I8 M).mem_nhds hi,?_⟩
    intro a _ hs
    refine ⟨fun _ => 0,contMDiff_const,?_⟩
    intro x
    have hx : (x:M) ∉ tsupport a := by
      have hb : (x:M) ∈ ((I8).interior M)ᶜ := by
        rw [ModelWithCorners.compl_interior]
        exact x.property
      exact fun hx => hb (hs hx)
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have h₀ : P (fun _ => 0) := ⟨fun _ => 0,contMDiff_const,by simp⟩
  have hadd : ∀ a b : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) ∞ a → ContMDiff I8 𝓘(ℝ,ℝ) ∞ b →
      P a → P b → P (fun x => a x + b x) := by
    rintro a b _ _ ⟨v,hv,he⟩ ⟨w,hw,hf⟩
    exact ⟨_,hv.add hw,fun x => by change v x + w x = (a x + b x) * _; rw [he,hf,add_mul]⟩
  obtain ⟨F,hF,he⟩ := local_to_one hL h₀ hadd
  exact ⟨F,hF,normal_of_pointwise hc (fun x => by simpa only [one_mul] using he x)⟩

end Body


end BoundaryArea.Eight
end
/-! 零阶正交关系的正则性归约。只要求存在 C⁴ 代表元，不要求其法向导数。 -/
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
local instance fourthTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem Body
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)] [PreconnectedSpace M]
variable {k : ℝ}

def C4Kernel (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∀ y : Sq (physical M),
    (∀ z ∈ Problem.image hc (physical_inside (M:=M)), (∫ x, y x*z x ∂physical M) = 0) →
    ∃ a : M → ℝ, ContMDiff I8 𝓘(ℝ,ℝ) 4 a ∧ ∀ᵐ x ∂physical M, y x = a x

theorem constants_of_C4 (hc : (height8.boundaryForm M).lower 1)
    (h : C4Kernel hc) : DensityTest hc := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro y hy
  obtain ⟨a,ha,he⟩ := h y hy
  obtain ⟨u,hu⟩ := extend_potential (show ContMDiff I8 𝓘(ℝ,ℝ) 3 a from ha.of_le (by norm_num))
  have ha' : ContMDiff I8 𝓘(ℝ,ℝ) 4 u.val := hu.symm ▸ ha
  obtain ⟨F,hF,hp⟩ := normal_lift hc ha'
  have heu : ∀ᵐ x ∂physical M, y x = u.val x := by rwa [hu]
  have hl := potential_locally_constant hc (zero_gradient_smooth_data hc hF hp heu hy)
  obtain ⟨x⟩ := (inferInstance : Nonempty ((I8).boundary M))
  exact ⟨u.val x,heu.mono fun z hz => hz.trans (hl.apply_eq_of_preconnectedSpace z x)⟩

def scaledC4 (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    (hk : 0 < k) : Prop :=
  let hs := Rescale.smooth (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  ∀ hc : (height8.boundaryForm M).lower 1, C4Kernel hc

theorem spectrum_of_C4 (hk : 0 < k) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) (h : scaledC4 M hk) : scaledSpectrum M hk := by
  apply spectrum_of_density_test hk hr hc
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact fun h' => constants_of_C4 h' (h h')


end BoundaryArea.Eight
end
