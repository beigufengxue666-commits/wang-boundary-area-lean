import BoundaryArea.GlobalArea

/-! 把全局极图的相对表示改写到终点本身的图，并在半空间外延拓。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance exitPatchTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

open LC.Wall

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem FullPolar.exit_patch (h : FullPolar c A) (hz : z ∈ A.toFlow.D)
    (hx : A.F z = (x:M)) :
    ∃ B : Space 4 → Space 4, ContDiffAt ℝ 1 B z ∧
      ∀ᶠ w in 𝓝[A.toFlow.D] z, A.F w ∈ (extChartAt I4 (x:M)).source ∧
        extChartAt I4 (x:M) (A.F w) = B w := by
  obtain ⟨q,_,B,_,_,hd,hh⟩ := h.metric z hz
  have hm := (mem_of_mem_nhdsWithin hz hh).1
  have hq := hm.1
  have hb := hm.2.1
  rw [hx] at hq hb
  have hp : (x:M) ∈ (extChartAt I4 (x:M)).source := mem_extChartAt_source _
  have hl : height4.h (B z) = 0 := by
    have hneg : ¬ 0 < height4.h (B z) := by
      intro hpos
      have hi : (x:M) ∈ (I4).interior M := by
        apply chart_interior hq
        rw [hb,interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      exact (show (x:M) ∈ ((I4).interior M)ᶜ by
        rw [ModelWithCorners.compl_interior]; exact x.property) hi
    have hr : B z ∈ range I4 := by rw [← hb]; exact mem_range_self _
    rw [height4.model] at hr
    exact le_antisymm (not_lt.mp hneg) hr
  let T := extChartAt I4 (x:M) ∘ (extChartAt I4 q).symm
  let b := EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hu : height4.h b = 1 := by
    change EuclideanSpace.single (0:Fin 4) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  have ht : ContDiffWithinAt ℝ (↑(1:ℕ)) T (pos height4.h) (B z) := by
    rw [← hb,← show range I4 = pos height4.h from height4.model]
    exact (change_smooth hq hp).of_le (by norm_num)
  obtain ⟨a,w,ha,hw⟩ := weights 1
  have hdiff : UniqueDiffOn ℝ (pos height4.h) := by
    rw [← show range I4 = pos height4.h from height4.model]
    exact (I4).uniqueDiffOn
  have he := prolong_smooth hdiff (fun i => (ha i).le) hu hl hw ht
  rw [Nat.cast_one] at he
  refine ⟨prolong height4.h b a w T ∘ B,he.comp _ hd,?_⟩
  have hv := (A.cont z hz.1).mono (show A.toFlow.D ⊆ A.T from inter_subset_left)
  have hn : A.F z ∈ (extChartAt I4 (x:M)).source := hx.symm ▸ hp
  filter_upwards [hh,hv.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hn)] with y hy hy'
  have hty : B y ∈ pos height4.h := by
    rw [← show range I4 = pos height4.h from height4.model,← hy.1.2.1]
    exact mem_range_self _
  refine ⟨hy',?_⟩
  rw [Function.comp_apply,inside b a w T hty,← hy.1.2.1]
  simp only [T,Function.comp_apply,(extChartAt I4 q).left_inv hy.1.1]

end BoundaryArea.Four
end

/-! 沿着真实弦反向计算终点高度的导数。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance arrivalSlopeTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

theorem Hits.ends (hc : (height4.boundaryForm M).lower 1) (h : Hits A.toFlow θ x)
    {B : Space 4 → Space 4} (l : ℝ) (hl : l = dist (p:M) (x:M))
    (hd : ContDiffAt ℝ 1 B (l • (θ:Space 4)))
    (hh : ∀ᶠ w in 𝓝[A.toFlow.D] (l • (θ:Space 4)),
      extChartAt I4 (x:M) (A.F w) = B w) :
    fderiv ℝ (height4.h ∘ B) (l • (θ:Space 4)) (θ:Space 4) < 0 := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 G (extChartAt I4 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  obtain ⟨r,hr,hray⟩ := d.start_ray he hg' height4.model (height4.zero_height x)
    (height_bent hc x he hm)
  have hp : 0 < l := hl.symm ▸ h.1
  have hm' : l • (θ:Space 4) ∈ A.toFlow.D := by rw [hl]; exact h.2.1
  have hu : UnitSegment (fun t => A.F (t • (θ:Space 4))) l := by rw [hl]; exact h.unit
  let a := min r l
  have ha : 0 < a := lt_min hr hp
  obtain ⟨w,_,hw,hw'⟩ := hray a ⟨ha,min_le_left _ _⟩ _
    (hu.backwards le_rfl (min_le_right r l)) (by simp only [sub_zero,hl,h.2.2])
  let z := l • (θ:Space 4)
  let T := fun t : ℝ => (l-t) • (θ:Space 4)
  have hT : T 0 = z := by simp [T,z]
  have ht : HasDerivAt T (-(θ:Space 4)) 0 := by
    simpa only [neg_smul,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).const_sub l).smul_const (θ:Space 4)
  have ht' : Tendsto T (𝓝[Icc 0 a] 0) (𝓝[A.toFlow.D] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by rw [← hT]; exact ht.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht₁
    have ht₂ : (l-t)/l ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (ht₁.2.trans (min_le_right _ _))) hp.le,
        (div_le_one hp).mpr (sub_le_self _ ht₁.1)⟩
    have hv := A.toFlow.star_D hm' ht₂
    rwa [smul_smul,div_mul_cancel₀ _ hp.ne'] at hv
  have hv : HasDerivAt (radial d.e w) w 0 := by
    have h₁ : DifferentiableAt ℝ d.e ((0:ℝ) • w) := by rw [zero_smul]; exact d.smooth.differentiableAt (by norm_num)
    have h₂ := radial_deriv h₁
    rwa [(d.begins w).2] at h₂
  have h₁ : DifferentiableAt ℝ (height4.h ∘ B) z :=
    height4.h.differentiableAt.comp _ (hd.differentiableAt le_rfl)
  have hh₁ := h₁.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht hT.symm
  have hh₂ : HasDerivWithinAt ((height4.h ∘ B) ∘ T) (height4.h w) (Icc 0 a) 0 := by
    apply (height4.h.hasFDerivAt.comp_hasDerivAt 0 hv).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      _ (left_mem_Icc.mpr ha.le)
    filter_upwards [self_mem_nhdsWithin,ht'.eventually hh] with t ht₁ ht₂
    exact congrArg height4.h (ht₂.symm.trans (hw' t ht₁).2)
  have hval := ((uniqueDiffOn_Icc ha) _ (left_mem_Icc.mpr ha.le)).eq_deriv _
    hh₁.hasDerivWithinAt hh₂
  rw [map_neg] at hval
  exact neg_pos.mp (hval.symm ▸ hw)

end BoundaryArea.Four
end

/-! 从径向非零导数构造边界方程的局部解。 -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → ℝ} {u : E} {l : ℝ}

theorem solve_last (hd : ContDiffAt ℝ 1 H (l • u)) (hz : H (l • u) = 0)
    (hn : fderiv ℝ H (l • u) u ≠ 0) :
    ∃ τ : E → ℝ, ContDiffAt ℝ 1 τ u ∧ τ u = l ∧
      (∀ᶠ v in 𝓝 u, H (τ v • v) = 0) ∧
      ∀ᶠ y : E × ℝ in 𝓝 (u,l), H (y.2 • y.1) = 0 → τ y.1 = y.2 := by
  haveI := FiniteDimensional.complete ℝ E
  let Q := fun y : E × ℝ => (y.1,H (y.2 • y.1))
  have hQ : ContDiffAt ℝ 1 Q (u,l) :=
    contDiffAt_fst.prodMk (hd.comp (u,l) (f:=fun y : E × ℝ => y.2 • y.1)
      (contDiffAt_snd.smul contDiffAt_fst))
  let D := fderiv ℝ Q (u,l)
  have hD : HasFDerivAt Q D (u,l) := (hQ.differentiableAt le_rfl).hasFDerivAt
  have h₁ : ∀ v, (D v).1 = v.1 := by
    have he : (ContinuousLinearMap.fst ℝ E ℝ).comp D = ContinuousLinearMap.fst ℝ E ℝ :=
      ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp (u,l) hD).unique
        (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    exact fun v => DFunLike.congr_fun he v
  have hu : HasDerivAt (fun s : ℝ => (u,s)) ((0:E),(1:ℝ)) l :=
    (hasDerivAt_const l u).prodMk (hasDerivAt_id' l)
  have hs : HasDerivAt (fun s : ℝ => s • u) u l := by
    simpa only [one_smul] using (hasDerivAt_id' l).smul_const u
  have h₂ : (D (0,1)).2 = fderiv ℝ H (l • u) u :=
    (show HasDerivAt (fun s => H (s • u)) (D (0,1)).2 l from
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt l (hD.comp_hasDerivAt l hu)).unique
      ((hd.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt l hs)
  have hi : Function.Injective D.toLinearMap := by
    suffices h : ∀ y, D y = 0 → y = 0 from fun a b he =>
      sub_eq_zero.mp (h (a-b) (by rw [map_sub]; exact sub_eq_zero.mpr he))
    rintro ⟨v,t⟩ h
    have e : v = 0 := (h₁ (v,t)).symm.trans (congrArg Prod.fst h)
    subst v
    have ht : (0,t) = t • ((0:E),(1:ℝ)) := by simp [Prod.smul_mk]
    rw [ht,map_smul] at h
    have hn' : D (0,1) ≠ 0 := fun e => hn (h₂.symm.trans (congrArg Prod.snd e))
    exact ht.trans (by rw [(smul_eq_zero.mp h).resolve_right hn',zero_smul])
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hj⟩).toContinuousLinearEquiv
  have H₁ : HasFDerivAt Q (L : E × ℝ →L[ℝ] E × ℝ) (u,l) := hD
  let e := hQ.toOpenPartialHomeomorph Q H₁ le_rfl
  have hm : (u,l) ∈ e.source := hQ.mem_toOpenPartialHomeomorph_source H₁ le_rfl
  have hc : ContDiffAt ℝ 1 e.symm (Q (u,l)) := hQ.to_localInverse H₁ le_rfl
  have h₀ : Q (u,l) = (u,0) := Prod.ext rfl hz
  have he : e (u,l) = (u,0) := h₀
  have hm' := e.map_source hm
  have hr := e.left_inv hm
  rw [he] at hm' hr
  rw [h₀] at hc
  refine ⟨fun v => (e.symm (v,0)).2,
    (hc.comp u (f:=fun v => (v,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).snd,
    congrArg Prod.snd hr,?_,?_⟩
  · filter_upwards [(continuous_id.prodMk (continuous_const (y:=(0:ℝ)))).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hm')] with v hv
    have h : Q (e.symm (v,0)) = (v,0) := e.right_inv hv
    have hf : (e.symm (v,0)).1 = v := congrArg Prod.fst h
    have hk : H ((e.symm (v,0)).2 • (e.symm (v,0)).1) = 0 := congrArg Prod.snd h
    rwa [hf] at hk
  filter_upwards [e.open_source.mem_nhds hm] with y hy
  intro hh
  have hf : e y = (y.1,0) := Prod.ext rfl hh
  exact congrArg Prod.snd ((congrArg e.symm hf.symm).trans (e.left_inv hy))

end BoundaryArea.LC
end

/-! 对命中方程求导，识别时间项和切向投影。 -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC

theorem time_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E} {τ : E → ℝ} {h : E →L[ℝ] ℝ} {u : E}
    (hτ : ContDiffAt ℝ 1 τ u) (hb : ContDiffAt ℝ 1 B (τ u • u))
    (he : ∀ᶠ v in 𝓝 u, h (B (τ v • v)) = 0)
    (hn : fderiv ℝ (h ∘ B) (τ u • u) u ≠ 0) :
    let q := fun v => B (τ v • v)
    let L := fderiv ℝ B (τ u • u)
    h (L u) ≠ 0 ∧ ∀ a, fderiv ℝ τ u a = -(τ u * h (L a)) / h (L u) ∧
      fderiv ℝ q u a = L (τ u • a + (fderiv ℝ τ u a) • u) ∧ h (fderiv ℝ q u a) = 0 := by
  let T := fun v => τ v • v
  let q := B ∘ T
  let L := fderiv ℝ B (τ u • u)
  have hT := (hτ.differentiableAt le_rfl).hasFDerivAt.fun_smul (hasFDerivAt_id u)
  have hB := (hb.differentiableAt le_rfl).hasFDerivAt
  have hd := hB.comp u (f:=T) hT
  have h₀ := (h.hasFDerivAt.comp u hd).congr_of_eventuallyEq
    (show (fun _ : E => (0:ℝ)) =ᶠ[𝓝 u] h ∘ q from he.mono fun _ hy => hy.symm)
  have hh := h₀.unique (hasFDerivAt_const (0:ℝ) u)
  rw [(h.hasFDerivAt.comp _ hB).fderiv] at hn
  have hp : h (L u) ≠ 0 := hn
  refine ⟨hp,?_⟩
  intro a
  have hz : h (L (τ u • a + (fderiv ℝ τ u a) • u)) = 0 := DFunLike.congr_fun hh a
  have hv : fderiv ℝ q u a = L (τ u • a + (fderiv ℝ τ u a) • u) := by
    rw [hd.fderiv]; rfl
  refine ⟨?_,hv,(congrArg h hv).trans hz⟩
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  apply (eq_div_iff hp).mpr
  linarith

end BoundaryArea.LC
end

/-! 末端坐标中的命中时间和命中位置，在所有实际命中方向上有共同的局部一阶延拓。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance derivHitsTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

theorem FullPolar.exit_differential [CompactSpace M] (k : FullPolar c A)
    (hc : (height4.boundaryForm M).lower 1) {X : Dir → (I4).boundary M} {R : Set Dir}
    (h : ∀ θ ∈ R, Hits A.toFlow θ (X θ)) (hθ : θ ∈ R) :
    let x := X θ
    let l := dist (p:M) (x:M)
    let z := l • (θ:Space 4)
    ∃ (B : Space 4 → Space 4) (τ : Space 4 → ℝ) (q : Space 4 → Space 4),
      ContDiffAt ℝ 1 B z ∧
      (∀ᶠ w in 𝓝[A.toFlow.D] z, extChartAt I4 (x:M) (A.F w) = B w) ∧
      τ (θ:Space 4) = l ∧ q = (fun v => B (τ v • v)) ∧
      ContDiffAt ℝ 1 τ (θ:Space 4) ∧ ContDiffAt ℝ 1 q (θ:Space 4) ∧
      (∀ᶠ v in 𝓝 (θ:Space 4), height4.h (q v) = 0) ∧
      (let L := fderiv ℝ B z
       height4.h (L (θ:Space 4)) < 0 ∧ ∀ a,
         fderiv ℝ τ (θ:Space 4) a = -(l * height4.h (L a)) / height4.h (L (θ:Space 4)) ∧
         fderiv ℝ q (θ:Space 4) a = L (l • a + (fderiv ℝ τ (θ:Space 4) a) • (θ:Space 4)) ∧
         height4.h (fderiv ℝ q (θ:Space 4) a) = 0) ∧
      ∀ᶠ ξ : Dir in 𝓝[R] θ, τ (ξ:Space 4) = dist (p:M) (X ξ:M) ∧
        (X ξ:M) ∈ (extChartAt I4 (x:M)).source ∧ q (ξ:Space 4) = extChartAt I4 (x:M) (X ξ:M) := by
  let x := X θ
  let l := fun ξ => dist (p:M) (X ξ:M)
  let z := fun ξ : Dir => l ξ • (ξ:Space 4)
  have hx : A.F (z θ) = (x:M) := (h θ hθ).2.2
  have hz : z θ ∈ A.toFlow.D := (h θ hθ).2.1
  obtain ⟨B,hd,hB⟩ := k.exit_patch hz hx
  have h₀ : height4.h (B (z θ)) = 0 := by
    rw [← (mem_of_mem_nhdsWithin hz hB).2,hx,height4.zero_height]
  have he := (h θ hθ).ends hc (l θ) rfl hd (hB.mono fun _ hw => hw.2)
  have hg : ContDiffAt ℝ 1 (height4.h ∘ B) (z θ) :=
    height4.h.contDiff.contDiffAt.comp _ hd
  obtain ⟨τ,hτ,hτ₀,hh,hu⟩ := solve_last (u:=(θ:Space 4)) (l:=l θ) hg h₀ he.ne
  have hδ : ContDiffAt ℝ 1 B (τ (θ:Space 4) • (θ:Space 4)) := by rw [hτ₀]; exact hd
  refine ⟨B,τ,fun v => B (τ v • v),hd,hB.mono (fun _ hw => hw.2),hτ₀,rfl,hτ,hδ.comp _ (f:=fun v => τ v • v) (hτ.smul contDiffAt_id),hh,?_,?_⟩
  · have hr := time_rule (h:=height4.h) hτ hδ hh (by rw [hτ₀]; exact he.ne)
    dsimp only at hr ⊢
    rw [hτ₀] at hr
    rw [(height4.h.hasFDerivAt.comp _ (hd.differentiableAt le_rfl).hasFDerivAt).fderiv] at he
    exact ⟨he,hr.2⟩
  have hX := k.hit_continuous hc h θ hθ
  have hl : ContinuousWithinAt l R θ :=
    continuousWithinAt_const.dist (continuous_subtype_val.continuousAt.comp_continuousWithinAt hX)
  have hc' : ContinuousWithinAt (fun ξ : Dir => (ξ:Space 4)) R θ :=
    continuous_subtype_val.continuousWithinAt
  have ht := (hc'.prodMk hl).tendsto
  have hs : Tendsto z (𝓝[R] θ) (𝓝[A.toFlow.D] (z θ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hl.smul hc').tendsto,by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact (h ξ hξ).2.1⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually hu,hs.eventually hB] with ξ hξ ht' hs'
  have hm : A.F (z ξ) = (X ξ:M) := (h ξ hξ).2.2
  rw [hm] at hs'
  have hheight : height4.h (B (z ξ)) = 0 := by
    rw [← hs'.2]
    have hn : (X ξ:M) ∈ ((I4).interior M)ᶜ := by rw [ModelWithCorners.compl_interior]; exact (X ξ).property
    have hp : ¬ 0 < height4.h (extChartAt I4 (x:M) (X ξ:M)) := by
      intro hpos
      apply hn
      apply chart_interior hs'.1
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    have hmem : extChartAt I4 (x:M) (X ξ:M) ∈ range I4 := mem_range_self _
    rw [height4.model] at hmem
    exact le_antisymm (not_lt.mp hp) hmem
  have he' : τ (ξ:Space 4) = l ξ := ht' hheight
  exact ⟨he',hs'.1,by rw [he']; exact hs'.2.symm⟩

end BoundaryArea.Four
end
