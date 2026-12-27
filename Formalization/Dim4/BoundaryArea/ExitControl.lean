import BoundaryArea.ChordMetric

/-! 在任意包含端点的图中取最短域的相对微分，不要求最短域是开集。 -/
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
local instance repWithinTwo : IsContMDiffRiemannianBundle I 2 E (fun y : M => TangentSpace I y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

omit [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem Represents.within {D : Set E} {K : E → E → E → ℝ} {u : E → M}
    (h : Represents I u D K z) (hz : z ∈ D) (hp : u z ∈ (extChartAt I p).source) :
    DifferentiableWithinAt ℝ (extChartAt I p ∘ u) D z := by
  obtain ⟨q,g,B,_,_,hb,hw⟩ := h
  have hm := (mem_of_mem_nhdsWithin hz hw).1
  let T := extChartAt I p ∘ (extChartAt I q).symm
  have ht : DifferentiableWithinAt ℝ T (range I) (B z) := by
    rw [← hm.2.1]
    exact (change_smooth hm.1 hp).differentiableWithinAt (by norm_num)
  have hd := hb.differentiableAt le_rfl
  have hv : ∀ᶠ y in 𝓝[D] z, B y ∈ range I ∧ (extChartAt I p ∘ u) y = (T ∘ B) y := by
    filter_upwards [hw] with y hy
    rw [Function.comp_apply,Function.comp_apply,← hy.1.2.1]
    exact ⟨mem_range_self _,by simp only [T,Function.comp_apply,(extChartAt I q).left_inv hy.1.1]⟩
  have hx := ht.comp z (hd.differentiableWithinAt (s:=D ∩ B ⁻¹' range I))
    (fun _ hy => hy.2)
  have hh : DifferentiableWithinAt ℝ (T ∘ B) D z :=
    hx.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (hv.mono fun _ hy => hy.1))
  exact hh.congr_of_eventuallyEq_of_mem (hv.mono fun _ hy => hy.2) hz

end BoundaryArea.LC
end

/-! 任意非平凡的最短弦在极点处严格横截边界。 -/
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

local instance poleHeightTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

def poleHeight (A : Polar (Space 4) p) :=
  height4.h ∘ (extChartAt I4 (p:M) ∘ A.F)

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem Hits.unit (h : Hits A.toFlow θ x) :
    UnitSegment (fun s => A.F (s • (θ:Space 4))) (dist (p:M) (x:M)) := by
  let l := dist (p:M) (x:M)
  have hl : 0 < l := h.1
  have hm : ‖l • (θ:Space 4)‖ = l := by
    rw [norm_smul,Angle.unit,Real.norm_of_nonneg hl.le,mul_one]
  have hk := normalize_segment (γ:=beam A.toFlow (l • (θ:Space 4))) hl
    (fun _ ha _ hb => (A.toFlow.straight h.2.1 ha hb).trans (by rw [hm]))
  simpa only [beam,smul_smul,div_mul_cancel₀ _ hl.ne'] using hk

theorem Hits.starts (hc : (height4.boundaryForm M).lower 1) (h : Hits A.toFlow θ x)
    {L : Space 4 →L[ℝ] ℝ} (hd : HasFDerivWithinAt (poleHeight A) L A.toFlow.D 0) :
    0 < L (θ:Space 4) := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨G,he,hg,hm⟩ := chart_extension (k:=3) (by decide) p
  have hg' : ContDiffAt ℝ 3 G (extChartAt I4 (p:M) (p:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  obtain ⟨r,hr,hh⟩ := d.start_ray he hg' height4.model (height4.zero_height p)
    (height_bent hc p he hm)
  let a := dist (p:M) (x:M)
  let l := min r a
  have ha : 0 < a := h.1
  have hl : 0 < l := lt_min hr ha
  have hsub := Icc_subset_Icc_right (a:=(0:ℝ)) (min_le_right r a)
  obtain ⟨w,_,hw,he'⟩ := hh l ⟨hl,min_le_left _ _⟩ (fun s => A.F (s • (θ:Space 4)))
    (fun s hs t ht => h.unit s (hsub hs) t (hsub ht)) (by simp [A.origin])
  have hx : HasDerivAt (fun s : ℝ => s • (θ:Space 4)) (θ:Space 4) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (θ:Space 4)
  have hy : MapsTo (fun s : ℝ => s • (θ:Space 4)) (Icc 0 l) A.toFlow.D := by
    intro t ht
    have hu := hsub ht
    have hv := A.toFlow.star_D h.2.1 (show t/a ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg hu.1 ha.le,(div_le_one ha).mpr hu.2⟩)
    change (t/a) • a • (θ:Space 4) ∈ A.toFlow.D at hv
    rwa [smul_smul,div_mul_cancel₀ _ ha.ne'] at hv
  have hv := hd.comp_hasDerivWithinAt_of_eq 0 hx.hasDerivWithinAt hy (zero_smul ℝ _).symm
  have hh' : HasDerivAt (radial d.e w) w 0 := by
    have h₁ : DifferentiableAt ℝ d.e ((0:ℝ) • w) := by
      rw [zero_smul]; exact d.smooth.differentiableAt (by norm_num)
    have h₂ := radial_deriv h₁
    rwa [(d.begins w).2] at h₂
  have hu := height4.h.hasFDerivAt.comp_hasDerivAt 0 hh'
  have hk : HasDerivWithinAt (poleHeight A ∘ (fun s : ℝ => s • (θ:Space 4)))
      (height4.h w) (Icc 0 l) 0 :=
    hu.hasDerivWithinAt.congr_of_mem (fun t ht => congrArg height4.h (he' t ht).2)
      (left_mem_Icc.mpr hl.le)
  rw [((uniqueDiffOn_Icc hl) _ (left_mem_Icc.mpr hl.le)).eq_deriv _ hv hk]
  exact hw

end BoundaryArea.Four
end

/-! 初速度方向与长度同时变化时，极点附近的命中长度有统一正下界。 -/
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

local instance smallConeTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

theorem small_cone {D : Set (Space 4)} {H : Space 4 → ℝ} {L : Space 4 →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt H L D 0) (h₀ : H 0 = 0) (hu : 0 < L (θ:Space 4)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ξ : Dir in 𝓝 θ, ∀ r ∈ Ioo 0 δ, r • (ξ:Space 4) ∈ D →
      0 < H (r • (ξ:Space 4)) := by
  let ε := L (θ:Space 4)/2
  have he : 0 < ε := half_pos hu
  have ht := (hasFDerivWithinAt_iff_tendsto.mp hd).eventually (gt_mem_nhds he)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp ht)
  refine ⟨δ,hδ,?_⟩
  have hf : Continuous (fun ξ : Dir => L (ξ:Space 4)) := L.continuous.comp continuous_subtype_val
  filter_upwards [hf.continuousAt.eventually (eventually_gt_nhds (half_lt_self hu))] with ξ hξ
  intro r hr hm
  have hn : ‖r • (ξ:Space 4)‖ = r := by
    rw [norm_smul,Angle.unit,Real.norm_of_nonneg hr.1.le,mul_one]
  have hx := h _ (show r • (ξ:Space 4) ∈ ball 0 δ by rw [mem_ball,dist_zero_right,hn]; exact hr.2) hm
  simp only [sub_zero,h₀,hn,map_smul,smul_eq_mul,Real.norm_eq_abs] at hx
  have hl := (abs_lt.mp ((inv_mul_lt_iff₀ hr.1).mp hx)).1
  linarith [mul_lt_mul_of_pos_left (show ε < L (ξ:Space 4) from hξ) hr.1]

end BoundaryArea.Four
end

/-! 用相对微分排除命中弦在非平凡命中方向附近缩至零长，再用闭图证明连续性。 -/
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

local instance hitTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

theorem FullPolar.hit_lower (k : FullPolar c A) (hc : (height4.boundaryForm M).lower 1)
    (h : Hits A.toFlow θ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ ξ in 𝓝 θ, ∀ y, Hits A.toFlow ξ y → ε ≤ dist (p:M) (y:M) := by
  obtain ⟨f,_,b,hh,_⟩ := k.localDisk
  have h₀ : (0:Space 4) ∈ A.toFlow.D := by rw [hh.shortest]; exact hh.contains b.origin_mem
  have hp : A.F 0 ∈ (extChartAt I4 (p:M)).source := by rw [A.origin]; exact mem_extChartAt_source _
  have hd : DifferentiableWithinAt ℝ (poleHeight A) A.toFlow.D 0 :=
    height4.h.differentiableAt.comp_differentiableWithinAt _ ((k.metric 0 h₀).within h₀ hp)
  have hz : poleHeight A 0 = 0 := by
    simp only [poleHeight,Function.comp_apply,A.origin,height4.zero_height p]
  obtain ⟨δ,hδ,hcone⟩ := small_cone hd.hasFDerivWithinAt hz (h.starts hc hd.hasFDerivWithinAt)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (extChartAt_source_mem_nhds (I:=I4) (p:M))
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  filter_upwards [hcone] with ξ hξ
  intro y hy
  by_contra! he
  have ho : (y:M) ∈ (extChartAt I4 (p:M)).source :=
    hr' (by rw [mem_ball,dist_comm]; exact he.trans_le (min_le_right _ _))
  have hv := hξ _ ⟨hy.1,he.trans_le (min_le_left _ _)⟩ hy.2.1
  simp only [poleHeight,Function.comp_apply,hy.2.2] at hv
  have hb : (y:M) ∈ ((I4).interior M)ᶜ := by rw [ModelWithCorners.compl_interior]; exact y.property
  apply hb
  apply chart_interior ho
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hv

theorem FullPolar.hit_continuous [CompactSpace M] (k : FullPolar c A)
    (hc : (height4.boundaryForm M).lower 1) {X : Dir → (I4).boundary M} {R : Set Dir}
    (h : ∀ θ ∈ R, Hits A.toFlow θ (X θ)) : ContinuousOn X R := by
  intro θ hθ
  obtain ⟨r,hr,hh⟩ := k.hit_lower hc (h θ hθ)
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  let S := {y : (I4).boundary M | ε ≤ dist y (X θ)}
  have hs : IsClosed S := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hn : θ ∉ {ξ | ∃ y ∈ S, r ≤ dist (p:M) (y:M) ∧ Hits A.toFlow ξ y} := by
    rintro ⟨y,hy,_,he⟩
    have he' := he.unique hc (h θ hθ)
    have hy' : ε ≤ dist y (X θ) := hy
    rw [he',dist_self] at hy'
    exact hε.not_ge hy'
  have hu := (closed_hits (F:=A.toFlow) hs hr).isOpen_compl.mem_nhds hn
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu,
    hh.filter_mono nhdsWithin_le_nhds] with ξ hξ h₁ h₂
  exact lt_of_not_ge (fun he => h₁ ⟨X ξ,he,h₂ _ (h ξ hξ),h ξ hξ⟩)

end BoundaryArea.Four
end

/-! 用全局极坐标的实际出口，按正则原像优先的规则选择反向射线。 -/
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

local instance incomingTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

open Classical in
def activeExit (A : Polar (Space 4) p) (D : Dir → Mat 3) (θ : Dir) :=
  if (D θ).det ≠ 0 then exitPoint A.toFlow θ else p

omit [IsManifold I4 3 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem active_hit {D : Dir → Mat 3} (hx : activeExit A D θ ≠ p) :
    Hits A.toFlow θ (activeExit A D θ) := by
  by_cases h : (D θ).det ≠ 0
  · rw [activeExit,if_pos h,exitPoint] at hx ⊢
    by_cases k : ∃ x, Hits A.toFlow θ x
    · rw [dif_pos k]; exact k.choose_spec
    · rw [dif_neg k] at hx; exact (hx rfl).elim
  · rw [activeExit,if_neg h] at hx
    exact (hx rfl).elim

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem FullPolar.facing (h : FullPolar c A) {D : Dir → Mat 3}
    (hx : activeExit A D θ ≠ p) : θ ∈ Angle.facing c := by
  obtain ⟨_,_,_,k,_⟩ := h.localDisk
  exact (active_hit hx).inward k

variable [CompactSpace M]
    (hc : (height4.boundaryForm M).lower 1) (c : Dir)

def polarAt (p : (I4).boundary M) := (normalized_polar4 hc p c).choose

theorem polarAt_full (p : (I4).boundary M) : FullPolar c (polarAt hc c p) :=
  (normalized_polar4 hc p c).choose_spec.1

theorem polarAt_origin (p : (I4).boundary M) : WithOrigin c (polarAt hc c p) :=
  (normalized_polar4 hc p c).choose_spec.2

variable (D : (I4).boundary M → Dir → Mat 3)

def landing (p : (I4).boundary M) := activeExit (polarAt hc c p) (D p)

def regularDirs (p : (I4).boundary M) := {u : Dir | (D p u).det ≠ 0}

theorem arrival_exists (p x : (I4).boundary M) (hx : x ≠ p) :
    ∃ θ ∈ Angle.facing c, exitPoint (polarAt hc c p).toFlow θ = x := by
  obtain ⟨_,_,_,k,_⟩ := (polarAt_full hc c p).localDisk
  exact exit_onto hc k (show x ∈ ({p}ᶜ : Set ((I4).boundary M)) from hx)

open Classical in
def incoming (p x : (I4).boundary M) :=
  if h : x ∈ landing hc c D p '' regularDirs D p then h.choose
  else if hx : x ≠ p then (arrival_exists hc c p x hx).choose else c

def cosine (pair : (I4).boundary M × (I4).boundary M) :=
  inner ℝ (incoming hc c D pair.2 pair.1 : Space 4) (c:Space 4)

theorem cosine_pos (hx : x ≠ p) : 0 < cosine hc c D (x,p) := by
  change incoming hc c D p x ∈ Angle.facing c
  unfold incoming
  split
  · rename_i h
    have he : landing hc c D p h.choose = x := h.choose_spec.2
    exact (polarAt_full hc c p).facing (D:=D p) (he.symm ▸ hx : landing hc c D p h.choose ≠ p)
  · exact (arrival_exists hc c p x hx).choose_spec.1

theorem reverse_cosine (hi : InjOn (landing hc c D p) (regularDirs D p))
    (hu : θ ∈ regularDirs D p) :
    cosine hc c D (landing hc c D p θ,p) = inner ℝ (θ:Space 4) (c:Space 4) := by
  have he : landing hc c D p θ ∈ landing hc c D p '' regularDirs D p := ⟨θ,hu,rfl⟩
  have ha : incoming hc c D p (landing hc c D p θ) = θ := by
    rw [incoming,dif_pos he]
    exact hi he.choose_spec.1 hu he.choose_spec.2
  simp only [cosine,ha]

end BoundaryArea.Four
end

/-! 由正则出口及开弦上的变分数据组装原面积证明所需的几何对象。 -/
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

local instance completeChordTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

structure ChordInput (A : Polar (Space 4) p) (x : (I4).boundary M) (θ : Dir)
    (C D : Mat 3) (b : ℝ) where
  cols : Columns I4 (fun s => A.F (s • (θ:Space 4))) (2*half (p,x))
  tests : Tests I4 (fun s => A.F (s • (θ:Space 4))) (p:M) (x:M) cols.variation
  blocks : ExitBlocks b (cols.J (2*half (p,x))) D
  d : ℝ
  data : DirectionJet cols.variation C b d
  transverse : Space 4 → Coeff 3
  jacobi : OpenJacobi A θ cols.variation transverse

variable {C D : Mat 3} {b : ℝ}

omit [IsRiemannianManifold I4 M] in
theorem ChordInput.distinct (h : ChordInput A x θ C D b) : p ≠ x := by
  intro e
  have hl := h.cols.length
  rw [Shot.length_eq,e,dist_self] at hl
  exact lt_irrefl _ hl

def ChordInput.complete (h : ChordInput A x θ C D b)
    (hf : FullPolar c A) (hs : ShortCharts ((I4).interior M))
    (hx : Hits A.toFlow θ x) (hd : D.det ≠ 0) (hb : 0 < b) :
    MetricRay A x θ C D b h.d (h.cols.J (2*half (p,x))).det := by
  have hm : (2*half (p,x)) • (θ:Space 4) ∈ A.toFlow.D := by
    rw [Shot.length_eq]
    exact hx.2.1
  exact ⟨h.cols,h.distinct,hb,h.tests,h.blocks,hd,rfl,h.data,hm.1,
    by rw [Shot.length_eq]; exact hx.2.2,h.transverse,
    hf.closed_formula hs h.cols.length hm h.jacobi⟩

end BoundaryArea.Four
end
