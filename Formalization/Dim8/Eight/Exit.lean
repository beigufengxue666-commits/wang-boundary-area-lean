import Eight.Polar


attribute [local irreducible] Matrix.detRowAlternating

/-! ## ChordMetric -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 全局拉回在内点等于中心图中的严格微分拉回。开段上的横向 Jacobi 恒等式自动延续到整条闭弦。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance centeredBeamTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem FullPolar.center (h : FullPolar c A) (hz : z ∈ A.toFlow.D)
    (hi : A.F z ∈ (I8).interior M) :
    let B := extChartAt I8 (A.F z) ∘ A.F
    HasStrictFDerivAt B (fderiv ℝ B z) z ∧ ∀ a b, centerPull I8 A.F z a b = A.G z a b := by
  obtain ⟨_,_,_,hg,_,hd,he⟩ := h.metric z hz
  obtain ⟨hm,hk⟩ := mem_of_mem_nhdsWithin hz he
  rw [hk]
  exact hm.pull hd hg hi

omit [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem beam_inside (hs : ShortCharts ((I8).interior M))
    {l : ℝ} (hl : 0 < l) (ht : l • (θ:Space 8) ∈ A.toFlow.D) {s : ℝ}
    (hu : s ∈ Ioo 0 l) :
    s • (θ:Space 8) ∈ A.toFlow.D ∧ A.F (s • (θ:Space 8)) ∈ (I8).interior M := by
  have hv : s/l ∈ Ioo (0:ℝ) 1 := ⟨div_pos hu.1 hl,(div_lt_one hl).mpr hu.2⟩
  have hn : (θ:Space 8) ≠ 0 := norm_pos_iff.mp (by rw [Angle.unit]; norm_num)
  have hh := A.toFlow.star_D ht (Ioo_subset_Icc_self hv)
  have hi := A.toFlow.before hs _ ht (smul_ne_zero hl.ne' hn) _ hv
  rw [smul_smul,div_mul_cancel₀ _ hl.ne'] at hh hi
  exact ⟨hh,hi⟩

theorem variation_pair_continuous {l : ℝ} (v : Variation 7 l) (a b : Coeff 7) :
    Continuous (fun s => (v.A s *ᵥ a) ⬝ᵥ (v.A s *ᵥ b)) := by
  have hm (u : Coeff 7) (i : Fin 7) : Continuous (fun s => (v.A s *ᵥ u) i) := by
    simp only [mulVec,dotProduct]
    exact continuous_finset_sum _ fun j _ =>
      (continuous_iff_continuousAt.mpr (fun s => (v.first s i j).continuousAt)).mul continuous_const
  exact continuous_finset_sum _ fun i _ => (hm a i).mul (hm b i)

end BoundaryArea.Eight
end

/-! 将开弦上未归一化的 Jacobi 内积等式传给闭弦，消除两端微分条件。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance chordTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

def OpenJacobi {l : ℝ} (A : Polar (Space 8) p) (θ : Dir) (v : Variation 7 l)
    (u : Space 8 → Coeff 7) : Prop :=
  ∀ s ∈ Ioo 0 l, ∀ a b, s^2 * (centerPull I8 A.F (s • (θ:Space 8)) a b -
    inner ℝ a b + u a ⬝ᵥ u b) = (v.J s *ᵥ u a) ⬝ᵥ (v.J s *ᵥ u b)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem FullPolar.closed_formula (h : FullPolar c A)
    (hs : ShortCharts ((I8).interior M)) {l : ℝ}
    (hl : 0 < l) (ht : l • (θ:Space 8) ∈ A.toFlow.D)
    {v : Variation 7 l} {u : Space 8 → Coeff 7} (hj : OpenJacobi A θ v u) :
    ∀ s ∈ Icc 0 l, ∀ a b, A.G (s • (θ:Space 8)) a b = inner ℝ a b +
      ((v.A s *ᵥ u a) ⬝ᵥ (v.A s *ᵥ u b) - u a ⬝ᵥ u b) := by
  intro s h₀ a b
  have hc : ContinuousOn (fun t : ℝ => A.G (t • (θ:Space 8)) a b) (Icc 0 l) := by
    apply (A.smoothMetric a b).comp (continuous_id.smul continuous_const).continuousOn
    intro t h₁
    have hw := A.toFlow.star_D ht (show t/l ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg h₁.1 hl.le,(div_le_one hl).mpr h₁.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at hw
  have hd : Continuous (fun t => inner ℝ a b +
      ((v.A t *ᵥ u a) ⬝ᵥ (v.A t *ᵥ u b) - u a ⬝ᵥ u b)) :=
    continuous_const.add ((variation_pair_continuous v (u a) (u b)).sub continuous_const)
  have hm : s ∈ closure (Ioo 0 l) := by rw [closure_Ioo hl.ne]; exact h₀
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
  refine tendsto_nhds_unique_of_eventuallyEq ((hc s h₀).mono Ioo_subset_Icc_self)
    (hd.continuousWithinAt (s:=Ioo 0 l)) ?_
  filter_upwards [self_mem_nhdsWithin] with t h₁
  obtain ⟨hw,hi⟩ := beam_inside hs hl ht h₁
  have he := hj t h₁ a b
  rw [(h.center hw hi).2,v.jac,smul_mulVec,smul_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at he
  have ht' : t^2 ≠ 0 := (pow_pos h₁.1 2).ne'
  apply mul_left_cancel₀ ht'
  dsimp only
  linear_combination he

end BoundaryArea.Eight
end
end

/-! ## ExitControl -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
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
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance poleHeightTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

def poleHeight (A : Polar (Space 8) p) :=
  height8.h ∘ (extChartAt I8 (p:M) ∘ A.F)

omit [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem Hits.unit (h : Hits A.toFlow θ x) :
    UnitSegment (fun s => A.F (s • (θ:Space 8))) (dist (p:M) (x:M)) := by
  let l := dist (p:M) (x:M)
  have hl : 0 < l := h.1
  have hm : ‖l • (θ:Space 8)‖ = l := by
    rw [norm_smul,Angle.unit,Real.norm_of_nonneg hl.le,mul_one]
  have hk := normalize_segment (γ:=beam A.toFlow (l • (θ:Space 8))) hl
    (fun _ ha _ hb => (A.toFlow.straight h.2.1 ha hb).trans (by rw [hm]))
  simpa only [beam,smul_smul,div_mul_cancel₀ _ hl.ne'] using hk

theorem Hits.starts (hc : (height8.boundaryForm M).lower 1) (h : Hits A.toFlow θ x)
    {L : Space 8 →L[ℝ] ℝ} (hd : HasFDerivWithinAt (poleHeight A) L A.toFlow.D 0) :
    0 < L (θ:Space 8) := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hg,hm⟩ := chart_extension (k:=3) (by decide) p
  have hg' : ContDiffAt ℝ 3 G (extChartAt I8 (p:M) (p:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  obtain ⟨r,hr,hh⟩ := d.start_ray he hg' height8.model (height8.zero_height p)
    (height_bent hc p he hm)
  let a := dist (p:M) (x:M)
  let l := min r a
  have ha : 0 < a := h.1
  have hl : 0 < l := lt_min hr ha
  have hsub := Icc_subset_Icc_right (a:=(0:ℝ)) (min_le_right r a)
  obtain ⟨w,_,hw,he'⟩ := hh l ⟨hl,min_le_left _ _⟩ (fun s => A.F (s • (θ:Space 8)))
    (fun s hs t ht => h.unit s (hsub hs) t (hsub ht)) (by simp [A.origin])
  have hx : HasDerivAt (fun s : ℝ => s • (θ:Space 8)) (θ:Space 8) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (θ:Space 8)
  have hy : MapsTo (fun s : ℝ => s • (θ:Space 8)) (Icc 0 l) A.toFlow.D := by
    intro t ht
    have hu := hsub ht
    have hv := A.toFlow.star_D h.2.1 (show t/a ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg hu.1 ha.le,(div_le_one ha).mpr hu.2⟩)
    change (t/a) • a • (θ:Space 8) ∈ A.toFlow.D at hv
    rwa [smul_smul,div_mul_cancel₀ _ ha.ne'] at hv
  have hv := hd.comp_hasDerivWithinAt_of_eq 0 hx.hasDerivWithinAt hy (zero_smul ℝ _).symm
  have hh' : HasDerivAt (radial d.e w) w 0 := by
    have h₁ : DifferentiableAt ℝ d.e ((0:ℝ) • w) := by
      rw [zero_smul]; exact d.smooth.differentiableAt (by norm_num)
    have h₂ := radial_deriv h₁
    rwa [(d.begins w).2] at h₂
  have hu := height8.h.hasFDerivAt.comp_hasDerivAt 0 hh'
  have hk : HasDerivWithinAt (poleHeight A ∘ (fun s : ℝ => s • (θ:Space 8)))
      (height8.h w) (Icc 0 l) 0 :=
    hu.hasDerivWithinAt.congr_of_mem (fun t ht => congrArg height8.h (he' t ht).2)
      (left_mem_Icc.mpr hl.le)
  rw [((uniqueDiffOn_Icc hl) _ (left_mem_Icc.mpr hl.le)).eq_deriv _ hv hk]
  exact hw

end BoundaryArea.Eight
end

/-! 初速度方向与长度同时变化时，极点附近的命中长度有统一正下界。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance smallConeTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

theorem small_cone {D : Set (Space 8)} {H : Space 8 → ℝ} {L : Space 8 →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt H L D 0) (h₀ : H 0 = 0) (hu : 0 < L (θ:Space 8)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ξ : Dir in 𝓝 θ, ∀ r ∈ Ioo 0 δ, r • (ξ:Space 8) ∈ D →
      0 < H (r • (ξ:Space 8)) := by
  let ε := L (θ:Space 8)/2
  have he : 0 < ε := half_pos hu
  have ht := (hasFDerivWithinAt_iff_tendsto.mp hd).eventually (gt_mem_nhds he)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp ht)
  refine ⟨δ,hδ,?_⟩
  have hf : Continuous (fun ξ : Dir => L (ξ:Space 8)) := L.continuous.comp continuous_subtype_val
  filter_upwards [hf.continuousAt.eventually (eventually_gt_nhds (half_lt_self hu))] with ξ hξ
  intro r hr hm
  have hn : ‖r • (ξ:Space 8)‖ = r := by
    rw [norm_smul,Angle.unit,Real.norm_of_nonneg hr.1.le,mul_one]
  have hx := h _ (show r • (ξ:Space 8) ∈ ball 0 δ by rw [mem_ball,dist_zero_right,hn]; exact hr.2) hm
  simp only [sub_zero,h₀,hn,map_smul,smul_eq_mul,Real.norm_eq_abs] at hx
  have hl := (abs_lt.mp ((inv_mul_lt_iff₀ hr.1).mp hx)).1
  linarith [mul_lt_mul_of_pos_left (show ε < L (ξ:Space 8) from hξ) hr.1]

end BoundaryArea.Eight
end

/-! 用相对微分排除命中弦在非平凡命中方向附近缩至零长，再用闭图证明连续性。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance hitTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

theorem FullPolar.hit_lower (k : FullPolar c A) (hc : (height8.boundaryForm M).lower 1)
    (h : Hits A.toFlow θ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ ξ in 𝓝 θ, ∀ y, Hits A.toFlow ξ y → ε ≤ dist (p:M) (y:M) := by
  obtain ⟨f,_,b,hh,_⟩ := k.localDisk
  have h₀ : (0:Space 8) ∈ A.toFlow.D := by rw [hh.shortest]; exact hh.contains b.origin_mem
  have hp : A.F 0 ∈ (extChartAt I8 (p:M)).source := by rw [A.origin]; exact mem_extChartAt_source _
  have hd : DifferentiableWithinAt ℝ (poleHeight A) A.toFlow.D 0 :=
    height8.h.differentiableAt.comp_differentiableWithinAt _ ((k.metric 0 h₀).within h₀ hp)
  have hz : poleHeight A 0 = 0 := by
    simp only [poleHeight,Function.comp_apply,A.origin,height8.zero_height p]
  obtain ⟨δ,hδ,hcone⟩ := small_cone hd.hasFDerivWithinAt hz (h.starts hc hd.hasFDerivWithinAt)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (extChartAt_source_mem_nhds (I:=I8) (p:M))
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  filter_upwards [hcone] with ξ hξ
  intro y hy
  by_contra! he
  have ho : (y:M) ∈ (extChartAt I8 (p:M)).source :=
    hr' (by rw [mem_ball,dist_comm]; exact he.trans_le (min_le_right _ _))
  have hv := hξ _ ⟨hy.1,he.trans_le (min_le_left _ _)⟩ hy.2.1
  simp only [poleHeight,Function.comp_apply,hy.2.2] at hv
  have hb : (y:M) ∈ ((I8).interior M)ᶜ := by rw [ModelWithCorners.compl_interior]; exact y.property
  apply hb
  apply chart_interior ho
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hv

theorem FullPolar.hit_continuous [CompactSpace M] (k : FullPolar c A)
    (hc : (height8.boundaryForm M).lower 1) {X : Dir → (I8).boundary M} {R : Set Dir}
    (h : ∀ θ ∈ R, Hits A.toFlow θ (X θ)) : ContinuousOn X R := by
  intro θ hθ
  obtain ⟨r,hr,hh⟩ := k.hit_lower hc (h θ hθ)
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  let S := {y : (I8).boundary M | ε ≤ dist y (X θ)}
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

end BoundaryArea.Eight
end

/-! 用全局极坐标的实际出口，按正则原像优先的规则选择反向射线。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance incomingTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

open Classical in
def activeExit (A : Polar (Space 8) p) (D : Dir → Mat 7) (θ : Dir) :=
  if (D θ).det ≠ 0 then exitPoint A.toFlow θ else p

omit [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem active_hit {D : Dir → Mat 7} (hx : activeExit A D θ ≠ p) :
    Hits A.toFlow θ (activeExit A D θ) := by
  by_cases h : (D θ).det ≠ 0
  · rw [activeExit,if_pos h,exitPoint] at hx ⊢
    by_cases k : ∃ x, Hits A.toFlow θ x
    · rw [dif_pos k]; exact k.choose_spec
    · rw [dif_neg k] at hx; exact (hx rfl).elim
  · rw [activeExit,if_neg h] at hx
    exact (hx rfl).elim

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem FullPolar.facing (h : FullPolar c A) {D : Dir → Mat 7}
    (hx : activeExit A D θ ≠ p) : θ ∈ Angle.facing c := by
  obtain ⟨_,_,_,k,_⟩ := h.localDisk
  exact (active_hit hx).inward k

variable [CompactSpace M]
    (hc : (height8.boundaryForm M).lower 1) (c : Dir)

def polarAt (p : (I8).boundary M) := (normalized_polar8 hc p c).choose

theorem polarAt_full (p : (I8).boundary M) : FullPolar c (polarAt hc c p) :=
  (normalized_polar8 hc p c).choose_spec.1

theorem polarAt_origin (p : (I8).boundary M) : WithOrigin c (polarAt hc c p) :=
  (normalized_polar8 hc p c).choose_spec.2

variable (D : (I8).boundary M → Dir → Mat 7)

def landing (p : (I8).boundary M) := activeExit (polarAt hc c p) (D p)

def regularDirs (p : (I8).boundary M) := {u : Dir | (D p u).det ≠ 0}

theorem arrival_exists (p x : (I8).boundary M) (hx : x ≠ p) :
    ∃ θ ∈ Angle.facing c, exitPoint (polarAt hc c p).toFlow θ = x := by
  obtain ⟨_,_,_,k,_⟩ := (polarAt_full hc c p).localDisk
  exact exit_onto hc k (show x ∈ ({p}ᶜ : Set ((I8).boundary M)) from hx)

open Classical in
def incoming (p x : (I8).boundary M) :=
  if h : x ∈ landing hc c D p '' regularDirs D p then h.choose
  else if hx : x ≠ p then (arrival_exists hc c p x hx).choose else c

def cosine (pair : (I8).boundary M × (I8).boundary M) :=
  inner ℝ (incoming hc c D pair.2 pair.1 : Space 8) (c:Space 8)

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
    cosine hc c D (landing hc c D p θ,p) = inner ℝ (θ:Space 8) (c:Space 8) := by
  have he : landing hc c D p θ ∈ landing hc c D p '' regularDirs D p := ⟨θ,hu,rfl⟩
  have ha : incoming hc c D p (landing hc c D p θ) = θ := by
    rw [incoming,dif_pos he]
    exact hi he.choose_spec.1 hu he.choose_spec.2
  simp only [cosine,ha]

end BoundaryArea.Eight
end
end

/-! ## GlobalArea -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 终点只用一张正交换基矩阵。由它和 Jacobi 端点关系同时推出面积分块与散度中的投影关系。 -/
noncomputable section
set_option maxHeartbeats 850000
open Matrix Set
namespace BoundaryArea.Radial
variable {m : ℕ} {b l : ℝ} {C D J : Mat m}

structure EndFrame (b : ℝ) (J D : Mat m) where
  V : Coeff m
  u : Coeff m
  T : Mat m
  orth :
    let R : Ambient m := fromBlocks (fun _ _ => b : Mat 1)
      (fun _ j => V j : Matrix (Fin 1) (Fin m) ℝ)
      (fun i _ => u i : Matrix (Fin m) (Fin 1) ℝ) T
    R * Rᵀ = 1
  endMap : T * D = J

namespace EndFrame
variable (e : EndFrame b J D)

def B : Mat 1 := fun _ _ => b
def W : Matrix (Fin 1) (Fin m) ℝ := fun _ i => e.V i
def U : Matrix (Fin m) (Fin 1) ℝ := fun i _ => e.u i
def R : Ambient m := fromBlocks (B (b:=b)) e.W e.U e.T

theorem rows : B (b:=b) * (B (b:=b))ᵀ + e.W * e.Wᵀ = 1 ∧
    e.U * (B (b:=b))ᵀ + e.T * e.Wᵀ = 0 ∧ e.U * e.Uᵀ + e.T * e.Tᵀ = 1 := by
  have h : e.R * e.Rᵀ = 1 := e.orth
  unfold R at h
  rw [fromBlocks_transpose,fromBlocks_multiply,← fromBlocks_one] at h
  have hh := fromBlocks_inj.mp h
  exact ⟨hh.1,hh.2.2.1,hh.2.2.2⟩

theorem unit : e.V ⬝ᵥ e.V + b^2 = 1 := by
  have h := congrFun (congrFun e.rows.1 0) 0
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,W,Fin.sum_univ_one,
    Matrix.one_apply_eq] at h
  rw [add_comm,pow_two]
  exact h

theorem radial : e.T *ᵥ e.V = (-b) • e.u := by
  funext i
  have h := congrFun (congrFun e.rows.2.1 i) 0
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,W,U,Fin.sum_univ_one,
    Matrix.zero_apply] at h
  rw [Pi.smul_apply,smul_eq_mul,neg_mul,mul_comm b,eq_neg_iff_add_eq_zero,add_comm]
  exact h

theorem ortho : e.T * e.Tᵀ + vecMulVec e.u e.u = 1 := by
  have he : e.U * e.Uᵀ = vecMulVec e.u e.u := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,U,vecMulVec_apply]
  rw [add_comm,← he]
  exact e.rows.2.2

include e in
theorem blocks : ExitBlocks b J D := by
  have h : e.R * e.Rᵀ = 1 := e.orth
  refine ⟨1,e.R,e.W * D,e.Wᵀ,by simp,mul_eq_one_comm.mp h,?_⟩
  have hb : (B (b:=b))ᵀ = B (b:=b) := rfl
  have h₁ := e.rows.1
  have h₂ := e.rows.2.1
  rw [hb] at h₁ h₂
  rw [one_mul,R,fromBlocks_multiply]
  change fromBlocks _ _ _ _ = fromBlocks (B (b:=b) * B (b:=b) + _) _ (e.U * B (b:=b) + _) _
  rw [h₁,h₂,Matrix.mul_zero,zero_add,Matrix.mul_zero,zero_add,e.endMap]

end EndFrame
end BoundaryArea.Radial
end
end

/-! ## ExitDifferential -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 把全局极图的相对表示改写到终点本身的图，并在半空间外延拓。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance exitPatchTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

open LC.Wall

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem FullPolar.exit_patch (h : FullPolar c A) (hz : z ∈ A.toFlow.D)
    (hx : A.F z = (x:M)) :
    ∃ B : Space 8 → Space 8, ContDiffAt ℝ 1 B z ∧
      ∀ᶠ w in 𝓝[A.toFlow.D] z, A.F w ∈ (extChartAt I8 (x:M)).source ∧
        extChartAt I8 (x:M) (A.F w) = B w := by
  obtain ⟨q,_,B,_,_,hd,hh⟩ := h.metric z hz
  have hm := (mem_of_mem_nhdsWithin hz hh).1
  have hq := hm.1
  have hb := hm.2.1
  rw [hx] at hq hb
  have hp : (x:M) ∈ (extChartAt I8 (x:M)).source := mem_extChartAt_source _
  have hl : height8.h (B z) = 0 := by
    have hneg : ¬ 0 < height8.h (B z) := by
      intro hpos
      have hi : (x:M) ∈ (I8).interior M := by
        apply chart_interior hq
        rw [hb,interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      exact (show (x:M) ∈ ((I8).interior M)ᶜ by
        rw [ModelWithCorners.compl_interior]; exact x.property) hi
    have hr : B z ∈ range I8 := by rw [← hb]; exact mem_range_self _
    rw [height8.model] at hr
    exact le_antisymm (not_lt.mp hneg) hr
  let T := extChartAt I8 (x:M) ∘ (extChartAt I8 q).symm
  let b := EuclideanSpace.single (0:Fin 8) (1:ℝ)
  have hu : height8.h b = 1 := by
    change EuclideanSpace.single (0:Fin 8) (1:ℝ) 0 = 1
    simp [EuclideanSpace.single_apply]
  have ht : ContDiffWithinAt ℝ (↑(1:ℕ)) T (pos height8.h) (B z) := by
    rw [← hb,← show range I8 = pos height8.h from height8.model]
    exact (change_smooth hq hp).of_le (by norm_num)
  obtain ⟨a,w,ha,hw⟩ := weights 1
  have hdiff : UniqueDiffOn ℝ (pos height8.h) := by
    rw [← show range I8 = pos height8.h from height8.model]
    exact (I8).uniqueDiffOn
  have he := prolong_smooth hdiff (fun i => (ha i).le) hu hl hw ht
  rw [Nat.cast_one] at he
  refine ⟨prolong height8.h b a w T ∘ B,he.comp _ hd,?_⟩
  have hv := (A.cont z hz.1).mono (show A.toFlow.D ⊆ A.T from inter_subset_left)
  have hn : A.F z ∈ (extChartAt I8 (x:M)).source := hx.symm ▸ hp
  filter_upwards [hh,hv.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hn)] with y hy hy'
  have hty : B y ∈ pos height8.h := by
    rw [← show range I8 = pos height8.h from height8.model,← hy.1.2.1]
    exact mem_range_self _
  refine ⟨hy',?_⟩
  rw [Function.comp_apply,inside b a w T hty,← hy.1.2.1]
  simp only [T,Function.comp_apply,(extChartAt I8 q).left_inv hy.1.1]

end BoundaryArea.Eight
end

/-! 沿着真实弦反向计算终点高度的导数。 -/
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance arrivalSlopeTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

theorem Hits.ends (hc : (height8.boundaryForm M).lower 1) (h : Hits A.toFlow θ x)
    {B : Space 8 → Space 8} (l : ℝ) (hl : l = dist (p:M) (x:M))
    (hd : ContDiffAt ℝ 1 B (l • (θ:Space 8)))
    (hh : ∀ᶠ w in 𝓝[A.toFlow.D] (l • (θ:Space 8)),
      extChartAt I8 (x:M) (A.F w) = B w) :
    fderiv ℝ (height8.h ∘ B) (l • (θ:Space 8)) (θ:Space 8) < 0 := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨G,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 G (extChartAt I8 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  obtain ⟨r,hr,hray⟩ := d.start_ray he hg' height8.model (height8.zero_height x)
    (height_bent hc x he hm)
  have hp : 0 < l := hl.symm ▸ h.1
  have hm' : l • (θ:Space 8) ∈ A.toFlow.D := by rw [hl]; exact h.2.1
  have hu : UnitSegment (fun t => A.F (t • (θ:Space 8))) l := by rw [hl]; exact h.unit
  let a := min r l
  have ha : 0 < a := lt_min hr hp
  obtain ⟨w,_,hw,hw'⟩ := hray a ⟨ha,min_le_left _ _⟩ _
    (hu.backwards le_rfl (min_le_right r l)) (by simp only [sub_zero,hl,h.2.2])
  let z := l • (θ:Space 8)
  let T := fun t : ℝ => (l-t) • (θ:Space 8)
  have hT : T 0 = z := by simp [T,z]
  have ht : HasDerivAt T (-(θ:Space 8)) 0 := by
    simpa only [neg_smul,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).const_sub l).smul_const (θ:Space 8)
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
  have h₁ : DifferentiableAt ℝ (height8.h ∘ B) z :=
    height8.h.differentiableAt.comp _ (hd.differentiableAt le_rfl)
  have hh₁ := h₁.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht hT.symm
  have hh₂ : HasDerivWithinAt ((height8.h ∘ B) ∘ T) (height8.h w) (Icc 0 a) 0 := by
    apply (height8.h.hasFDerivAt.comp_hasDerivAt 0 hv).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      _ (left_mem_Icc.mpr ha.le)
    filter_upwards [self_mem_nhdsWithin,ht'.eventually hh] with t ht₁ ht₂
    exact congrArg height8.h (ht₂.symm.trans (hw' t ht₁).2)
  have hval := ((uniqueDiffOn_Icc ha) _ (left_mem_Icc.mpr ha.le)).eq_deriv _
    hh₁.hasDerivWithinAt hh₂
  rw [map_neg] at hval
  exact neg_pos.mp (hval.symm ▸ hw)

end BoundaryArea.Eight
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
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

local instance derivHitsTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I8).boundary M} {c : Dir} {f : Polar (Space 8) p} {F : Flow (Space 8) (p:M)}
    {z : Space 8}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {θ : Dir}

theorem FullPolar.exit_differential [CompactSpace M] (k : FullPolar c A)
    (hc : (height8.boundaryForm M).lower 1) {X : Dir → (I8).boundary M} {R : Set Dir}
    (h : ∀ θ ∈ R, Hits A.toFlow θ (X θ)) (hθ : θ ∈ R) :
    let x := X θ
    let l := dist (p:M) (x:M)
    let z := l • (θ:Space 8)
    ∃ (B : Space 8 → Space 8) (τ : Space 8 → ℝ) (q : Space 8 → Space 8),
      ContDiffAt ℝ 1 B z ∧
      (∀ᶠ w in 𝓝[A.toFlow.D] z, extChartAt I8 (x:M) (A.F w) = B w) ∧
      τ (θ:Space 8) = l ∧ q = (fun v => B (τ v • v)) ∧
      ContDiffAt ℝ 1 τ (θ:Space 8) ∧ ContDiffAt ℝ 1 q (θ:Space 8) ∧
      (∀ᶠ v in 𝓝 (θ:Space 8), height8.h (q v) = 0) ∧
      (let L := fderiv ℝ B z
       height8.h (L (θ:Space 8)) < 0 ∧ ∀ a,
         fderiv ℝ τ (θ:Space 8) a = -(l * height8.h (L a)) / height8.h (L (θ:Space 8)) ∧
         fderiv ℝ q (θ:Space 8) a = L (l • a + (fderiv ℝ τ (θ:Space 8) a) • (θ:Space 8)) ∧
         height8.h (fderiv ℝ q (θ:Space 8) a) = 0) ∧
      ∀ᶠ ξ : Dir in 𝓝[R] θ, τ (ξ:Space 8) = dist (p:M) (X ξ:M) ∧
        (X ξ:M) ∈ (extChartAt I8 (x:M)).source ∧ q (ξ:Space 8) = extChartAt I8 (x:M) (X ξ:M) := by
  let x := X θ
  let l := fun ξ => dist (p:M) (X ξ:M)
  let z := fun ξ : Dir => l ξ • (ξ:Space 8)
  have hx : A.F (z θ) = (x:M) := (h θ hθ).2.2
  have hz : z θ ∈ A.toFlow.D := (h θ hθ).2.1
  obtain ⟨B,hd,hB⟩ := k.exit_patch hz hx
  have h₀ : height8.h (B (z θ)) = 0 := by
    rw [← (mem_of_mem_nhdsWithin hz hB).2,hx,height8.zero_height]
  have he := (h θ hθ).ends hc (l θ) rfl hd (hB.mono fun _ hw => hw.2)
  have hg : ContDiffAt ℝ 1 (height8.h ∘ B) (z θ) :=
    height8.h.contDiff.contDiffAt.comp _ hd
  obtain ⟨τ,hτ,hτ₀,hh,hu⟩ := solve_last (u:=(θ:Space 8)) (l:=l θ) hg h₀ he.ne
  have hδ : ContDiffAt ℝ 1 B (τ (θ:Space 8) • (θ:Space 8)) := by rw [hτ₀]; exact hd
  refine ⟨B,τ,fun v => B (τ v • v),hd,hB.mono (fun _ hw => hw.2),hτ₀,rfl,hτ,hδ.comp _ (f:=fun v => τ v • v) (hτ.smul contDiffAt_id),hh,?_,?_⟩
  · have hr := time_rule (h:=height8.h) hτ hδ hh (by rw [hτ₀]; exact he.ne)
    dsimp only at hr ⊢
    rw [hτ₀] at hr
    rw [(height8.h.hasFDerivAt.comp _ (hd.differentiableAt le_rfl).hasFDerivAt).fderiv] at he
    exact ⟨he,hr.2⟩
  have hX := k.hit_continuous hc h θ hθ
  have hl : ContinuousWithinAt l R θ :=
    continuousWithinAt_const.dist (continuous_subtype_val.continuousAt.comp_continuousWithinAt hX)
  have hc' : ContinuousWithinAt (fun ξ : Dir => (ξ:Space 8)) R θ :=
    continuous_subtype_val.continuousWithinAt
  have ht := (hc'.prodMk hl).tendsto
  have hs : Tendsto z (𝓝[R] θ) (𝓝[A.toFlow.D] (z θ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hl.smul hc').tendsto,by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact (h ξ hξ).2.1⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually hu,hs.eventually hB] with ξ hξ ht' hs'
  have hm : A.F (z ξ) = (X ξ:M) := (h ξ hξ).2.2
  rw [hm] at hs'
  have hheight : height8.h (B (z ξ)) = 0 := by
    rw [← hs'.2]
    have hn : (X ξ:M) ∈ ((I8).interior M)ᶜ := by rw [ModelWithCorners.compl_interior]; exact (X ξ).property
    have hp : ¬ 0 < height8.h (extChartAt I8 (x:M) (X ξ:M)) := by
      intro hpos
      apply hn
      apply chart_interior hs'.1
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    have hmem : extChartAt I8 (x:M) (X ξ:M) ∈ range I8 := mem_range_self _
    rw [height8.model] at hmem
    exact le_antisymm (not_lt.mp hp) hmem
  have he' : τ (ξ:Space 8) = l ξ := ht' hheight
  exact ⟨he',hs'.1,by rw [he']; exact hs'.2.symm⟩

end BoundaryArea.Eight
end
end

/-! ## CoordinateExit -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 在真实命中集上构造正则集、导数矩阵和换元图。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

/-- 与极点、出口和最短条件无关的两组坐标。 -/
structure ExitCoordinates (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] where
  src : Dir → OpenPartialHomeomorph Dir (Space 7)
  dst : (I8).boundary M → OpenPartialHomeomorph ((I8).boundary M) (Space 7)
  src_mem : ∀ u, u ∈ (src u).source
  dst_mem : ∀ x, x ∈ (dst x).source
  source_orth : ∀ u, MetricVolume.OrthogonalChart (src u) u
  target_orth : ∀ x, MetricVolume.OrthogonalChart (dst x) x
  smooth : ∀ u, ContDiffAt ℝ 1 (fun a => ((src u).symm a : Space 8)) (src u u)
  project : ∀ x, ∃ T : Space 8 →L[ℝ] Space 7, ∀ᶠ y in 𝓝 x,
    dst x y = T (extChartAt I8 (x:M) (y:M))

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

def endpoint := exitPoint (polarAt hc c p).toFlow

def hitSet := {θ : Dir | Hits (polarAt hc c p).toFlow θ (endpoint hc c p θ)}

def expr (θ : Dir) :=
  e.dst (endpoint hc c p θ) ∘ endpoint hc c p ∘ (e.src θ).symm

def linear (θ : Dir) : Space 7 →L[ℝ] Space 7 :=
  fderiv ℝ (e.expr hc c p θ) (e.src θ θ)

def regularSet : Set Dir := interior {θ : Dir | θ ∈ hitSet hc c p ∧
    (∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p θ) → v = θ) ∧
    (e.linear hc c p θ).det ≠ 0}

open Classical in
def matrixAt (θ : Dir) : Mat 7 :=
  if θ ∈ e.regularSet hc c p then
    LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 7)) (PiLp.basisFun 2 ℝ (Fin 7))
      (e.linear hc c p θ).toLinearMap
  else 0

theorem det_at (θ : Dir) (hu : θ ∈ e.regularSet hc c p) :
    (e.matrixAt hc c p θ).det = (e.linear hc c p θ).det := by
  rw [matrixAt,if_pos hu,LinearMap.det_toMatrix]

theorem directions : regularDirs (e.matrixAt hc c) p = e.regularSet hc c p := by
  ext u
  change (e.matrixAt hc c p u).det ≠ 0 ↔ _
  by_cases h : u ∈ e.regularSet hc c p
  · rw [e.det_at hc c p u h]
    exact iff_of_true (interior_subset h).2.2 h
  rw [matrixAt,if_neg h,Matrix.det_zero]
  · exact iff_of_false (not_not.mpr rfl) h
  · infer_instance

theorem agrees {u : Dir} (hu : u ∈ regularDirs (e.matrixAt hc c) p) :
    landing hc c (e.matrixAt hc c) p u = endpoint hc c p u := if_pos hu

theorem injective : InjOn (landing hc c (e.matrixAt hc c) p) (regularDirs (e.matrixAt hc c) p) := by
  intro u hu v hv h
  rw [e.agrees hc c p hu,e.agrees hc c p hv] at h
  rw [e.directions hc c p] at hu hv
  apply (interior_subset hv).2.1
  rw [← h]
  exact (interior_subset hu).1

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem expr_smooth {u : Dir} (hu : u ∈ interior (hitSet hc c p)) :
    ContDiffAt ℝ 1 (e.expr hc c p u) (e.src u u) := by
  let X := endpoint hc c p
  let x := X u
  let P := e.src u
  let W := fun a => (P.symm a : Space 8)
  have hx : ∀ v ∈ hitSet hc c p, Hits (polarAt hc c p).toFlow v (X v) := fun _ hv => hv
  have hm := mem_interior_iff_mem_nhds.mp hu
  obtain ⟨B,τ,q,_,_,_,_,_,hq,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hx (interior_subset hu)
  obtain ⟨T,hT⟩ := e.project x
  have hX : ContinuousAt X u := ((polarAt_full hc c p).hit_continuous hc hx).continuousAt hm
  have hl : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 8) := congrArg Subtype.val hl
  have hq' : ContDiffAt ℝ 1 q (W (P u)) := hw.symm ▸ hq
  have h₁ : ContDiffAt ℝ 1 (T ∘ (q ∘ W)) (P u) :=
    T.contDiff.contDiffAt.comp _ (hq'.comp _ (e.smooth u))
  apply h₁.congr_of_eventuallyEq
  have hs : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hl] at ht
  rw [nhdsWithin_eq_nhds.mpr hm] at he
  filter_upwards [hs.eventually he,hs.eventually (hX.eventually hT)] with y hy hy'
  exact hy'.trans (congrArg T hy.2.2.symm)

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem exit_chart {u : Dir} (hu : u ∈ regularDirs (e.matrixAt hc c) p) :
    Nonempty (MetricVolume.Charts (Space 7) (landing hc c (e.matrixAt hc c) p)
      u |(e.matrixAt hc c p u).det|) := by
  let f := landing hc c (e.matrixAt hc c) p
  let P := e.src u
  let Q := e.dst (endpoint hc c p u)
  let L := e.linear hc c p u
  have hu' : u ∈ e.regularSet hc c p := by rwa [← e.directions hc c p]
  have hm : regularDirs (e.matrixAt hc c) p ∈ 𝓝 u := by
    rw [e.directions hc c p]
    exact isOpen_interior.mem_nhds hu'
  have hh : u ∈ interior (hitSet hc c p) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hu'] with v hv
    exact (interior_subset hv).1
  have h₀ : f u = endpoint hc c p u := e.agrees hc c p hu
  have hd : L.det ≠ 0 := (interior_subset hu').2.2
  let A := (LinearMap.equivOfDetNeZero L.toLinearMap hd).toContinuousLinearEquiv
  have ha : HasStrictFDerivAt (e.expr hc c p u) (A : Space 7 →L[ℝ] Space 7) (P u) :=
    (e.expr_smooth hc c p hh).hasStrictFDerivAt le_rfl
  have hq : f u ∈ Q.source := by rw [h₀]; exact e.dst_mem _
  have ho : MetricVolume.OrthogonalChart Q (f u) := by rw [h₀]; exact e.target_orth _
  refine ⟨⟨P,Q,A,e.src_mem _,hq,e.source_orth _,ho,?_,?_⟩⟩
  · apply ha.congr_of_eventuallyEq
    have hn : P.symm ⁻¹' regularDirs (e.matrixAt hc c) p ∈ 𝓝 (P u) := by
      apply (P.continuousAt_symm (P.map_source (e.src_mem u))).preimage_mem_nhds
      rwa [P.left_inv (e.src_mem u)]
    filter_upwards [hn] with y hy
    exact congrArg Q (e.agrees hc c p (u:=P.symm y) hy).symm
  · rw [e.det_at hc c p u hu']
    rfl

end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## RegularBranch -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 最短方向的稳定性、坐标无关的非奇异性和正则像补集的二择一。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable {F : Flow (Space 8) (p:M)}

omit [IsManifold I8 3 M] [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem Hits.nearby_directions {u : Dir} {x : (I8).boundary M}
    (hx : Hits F u x) (hs : ∀ v, Hits F v x → v = u)
    {W : Set Dir} (hw : W ∈ 𝓝 u) :
    ∀ᶠ y in 𝓝 x, ∀ v, Hits F v y → v ∈ W := by
  let S := Dir × (I8).boundary M
  let l := fun z : S => dist (p:M) (z.2:M)
  let B := fun z : S => l z • (z.1:Space 8)
  have hy : Continuous (fun z : S => (z.2:M)) := continuous_subtype_val.comp continuous_snd
  have hl : Continuous l := continuous_const.dist hy
  have hb : Continuous B := hl.smul (continuous_subtype_val.comp continuous_fst)
  let T := B ⁻¹' F.D
  have ht : ContinuousOn (fun z : S => F.F (B z)) T :=
    (F.cont.mono inter_subset_left).comp hb.continuousOn (mapsTo_preimage _ _)
  let U := T ∩ (fun z : S => dist (F.F (B z)) (z.2:M)) ⁻¹' {0}
  have hu : IsClosed U := (continuous_dist.comp_continuousOn (ht.prodMk hy.continuousOn))
    |>.preimage_isClosed_of_isClosed (F.closed_D.preimage hb) isClosed_singleton

  let A : Set S := Prod.fst ⁻¹' (interior W)ᶜ ∩ U
  have ha : IsClosed A := (isOpen_interior.isClosed_compl.preimage continuous_fst).inter hu
  have hc : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace _ ha
  have hn : x ∉ Prod.snd '' A := by
    rintro ⟨⟨v,y⟩,⟨hv,hv',he⟩,hy'⟩
    change y = x at hy'
    subst y
    have hm : Hits F v x := ⟨hx.1,hv',dist_eq_zero.mp he⟩
    exact hv (show v ∈ interior W from (hs _ hm).symm ▸ mem_interior_iff_mem_nhds.mpr hw)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy'
  intro v hv
  by_contra hv'
  exact hy' ⟨(v,y),⟨fun h => hv' (interior_subset h),hv.2.1,dist_eq_zero.mpr hv.2.2⟩,rfl⟩

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem hit_of_ne {u : Dir} (h : endpoint hc c p u ≠ p) :
    Hits (polarAt hc c p).toFlow u (endpoint hc c p u) := by
  unfold endpoint exitPoint at *
  split
  · rename_i hs
    exact hs.choose_spec
  · rename_i hs
    rw [dif_neg hs] at h
    exact (h rfl).elim

/-- 唯一命中和局部单射延拓迫使附近方向全部命中。 -/
theorem realized {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I8).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {W : Set Dir} (hw : W ∈ 𝓝 u) (hi : InjOn G W) :
    ∀ᶠ v in 𝓝 u, v ∈ hitSet hc c p ∧ G v = endpoint hc c p v ∧
      ∀ w, Hits (polarAt hc c p).toFlow w (endpoint hc c p v) → w = v := by
  have hx : Hits (polarAt hc c p).toFlow u (endpoint hc c p u) := hu
  have hm : G u = endpoint hc c p u := by
    have hv := mem_of_mem_nhdsWithin hu (show {v | G v = endpoint hc c p v} ∈ 𝓝[hitSet hc c p] u from ha)
    exact hv
  have ht : Tendsto G (𝓝 u) (𝓝 (endpoint hc c p u)) := by rw [← hm]; exact hG.tendsto
  have hn : endpoint hc c p u ≠ p := by
    intro h
    have h₀ := hx.1
    rw [h,dist_self] at h₀
    exact lt_irrefl _ h₀
  let A := {v | v ∈ hitSet hc c p → G v = endpoint hc c p v}
  have hA : A ∈ 𝓝 u := eventually_nhdsWithin_iff.mp ha
  have hd := hx.nearby_directions hs (inter_mem hw hA)
  filter_upwards [hw,ht.eventually hd,ht.eventually (eventually_ne_nhds hn)] with v hv h₁ h₂
  have hh (w : Dir) (h : Hits (polarAt hc c p).toFlow w (G v)) : w = v := by
    obtain ⟨h₃,h₄⟩ := h₁ w h
    have he : endpoint hc c p w = G v := exit_eq hc h
    have h₅ : w ∈ hitSet hc c p := by
      change Hits _ w (endpoint hc c p w)
      rwa [he]
    exact hi h₃ hv ((h₄ h₅).trans he)
  obtain ⟨w,_,hw'⟩ := arrival_exists hc c p (G v) h₂
  change endpoint hc c p w = G v at hw'
  have hw₀ := hit_of_ne hc c p (u:=w) (hw'.symm ▸ h₂)
  rw [hw'] at hw₀
  have he : w = v := hh w hw₀
  subst w
  exact ⟨hit_of_ne hc c p (hw'.symm ▸ h₂),hw'.symm,by rw [hw']; exact hh⟩

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem Charts.distance_lower (d : Charts E F x a) (hc : ContinuousAt F x) :
    ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ K * dist (F u) (F v) := by
  obtain ⟨G,he,hg⟩ := d.normalized
  obtain ⟨U,hu,h₁,h₂⟩ := coordinate_bound (G:=G) (L:=(d.L : E →L[ℝ] E))
    (K:=2) (by norm_num) d.hp d.hq hc he hg
  let T := d.L.symm.toContinuousLinearMap
  refine ⟨4*(‖T‖+1),by positivity,U,hu,?_⟩
  intro u hu v hv
  have hl := T.le_opNorm (d.L (d.P u) - d.L (d.P v))
  rw [map_sub] at hl
  have ht (z : E) : T (d.L z) = z := d.L.symm_apply_apply _
  rw [ht,ht,← dist_eq_norm,← dist_eq_norm] at hl
  have ha := (h₁ u hu v hv).2
  have hb := (h₂ u hu v hv).2
  simp only [id_eq,comp_apply,NNReal.coe_ofNat] at ha hb
  change dist (d.L (d.P u)) (d.L (d.P v)) ≤ 2 * dist (F u) (F v) at hb
  linarith only [ha,hl,mul_le_mul_of_nonneg_left hb (norm_nonneg T),dist_nonneg (x:=F u) (y:=F v)]

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem det_of_lower [FiniteDimensional ℝ E] {g : E → E} {z : E} {L : E →L[ℝ] E}
    (h : HasStrictFDerivAt g L z) {K : ℝ} (hk : 0 < K)
    (hl : ∀ᶠ y in 𝓝 z, dist y z ≤ K * dist (g y) (g z)) : L.det ≠ 0 := by
  let c : ℝ≥0 := ⟨(2*K)⁻¹,by positivity⟩
  obtain ⟨U,hu,hU⟩ := h.approximates_deriv_on_nhds (c:=c) (Or.inr (show 0 < c by
    change 0 < (2*K)⁻¹; positivity))
  have hz : ∀ v : E, L v = 0 → v = 0 := by
    intro v hv
    have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ => z+t • v) := by fun_prop
      simpa using hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨t,hm,ht₁,ht₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (ht.eventually (inter_mem hu hl : _ ∈ 𝓝 z))).exists
    have hh := hU _ ht₁ z (mem_of_mem_nhds hu)
    rw [add_sub_cancel_left,map_smul,hv,smul_zero,sub_zero,← dist_eq_norm] at hh
    change dist (g (z+t • v)) (g z) ≤ (2*K)⁻¹ * ‖t • v‖ at hh
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
    have h₁ : dist (z+t • v) z ≤ K * dist (g (z+t • v)) (g z) := ht₂
    rw [dist_eq_norm,add_sub_cancel_left] at h₁
    have hzero : ‖t • v‖ = 0 := by linarith only [hh,h₁,norm_nonneg (t • v)]
    exact (smul_eq_zero.mp (norm_eq_zero.mp hzero)).resolve_left (ne_of_gt (show 0 < t from hm))
  have hi : Injective L.toLinearMap := fun a b he =>
    sub_eq_zero.mp (hz (a-b) (by rw [map_sub]; exact sub_eq_zero.mpr he))
  have hu' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact isUnit_iff_ne_zero.mp (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hu'⟩).isUnit_det'

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem coord_nonsingular [FiniteDimensional ℝ E]
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    (hc : ContinuousAt F x)
    (hd : ContDiffAt ℝ 1 (Q ∘ F ∘ P.symm) (P x))
    {K : ℝ} (hk : 0 < K) (hl : ∀ᶠ y in 𝓝 x, dist y x ≤ K * dist (F y) (F x)) :
    (fderiv ℝ (Q ∘ F ∘ P.symm) (P x)).det ≠ 0 := by
  apply det_of_lower (hd.hasStrictFDerivAt le_rfl) (K:=2*(K*2)) (by positivity)
  obtain ⟨U,hu,hU⟩ := hp.2 2 (by norm_num)
  obtain ⟨V,hv,hV⟩ := hq.2 2 (by norm_num)
  have ht : Tendsto P.symm (𝓝 (P x)) (𝓝 x) := by
    have ht₁ := (P.continuousAt_symm (P.map_source hm)).tendsto
    rwa [P.left_inv hm] at ht₁
  filter_upwards [P.open_target.mem_nhds (P.map_source hm),ht.eventually hl,
    ht.eventually (eventually_mem_set.mpr hu),
    ht.eventually (hc.eventually (eventually_mem_set.mpr hv))] with y hy h₁ h₂ h₃
  have ha := (hU (P.symm y) h₂ x (mem_of_mem_nhds hu)).1
  have hb := (hV (F (P.symm y)) h₃ (F x) (mem_of_mem_nhds hv)).2
  rw [P.right_inv hy] at ha
  simp only [id_eq,NNReal.coe_ofNat] at ha hb
  simp only [comp_apply,P.left_inv hm,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hb hk.le)) (by norm_num))

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem branch_chart {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hn : F x ∈ Q.source)
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    {ψ : E → E} {A : E ≃L[ℝ] E} (hd : HasStrictFDerivAt ψ (A : E →L[ℝ] E) (P x))
    (hx : ψ (P x) = Q (F x)) (ha : ∀ᶠ u in 𝓝[R] x, F u ∈ Q.source ∧ ψ (P u) = Q (F u)) :
    ∃ G : X → Y, ContinuousAt G x ∧ G =ᶠ[𝓝[R] x] F ∧
      Nonempty (Charts E G x |(A : E →L[ℝ] E).det|) := by
  let G := Q.symm ∘ ψ ∘ P
  have h₀ : G x = F x := by simp only [G,comp_apply,hx,Q.left_inv hn]
  have ht : ψ (P x) ∈ Q.target := hx.symm ▸ Q.map_source hn
  refine ⟨G,((Q.continuousAt_symm ht).comp hd.continuousAt).comp hp.1,?_,?_⟩
  · filter_upwards [ha] with v hv
    simp only [G,comp_apply,hv.2,Q.left_inv hv.1]
  refine ⟨⟨P,Q,A,hm,by rwa [h₀],hp,by rwa [h₀],?_,rfl⟩⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [P.open_target.mem_nhds (P.map_source hm),
    hd.continuousAt.preimage_mem_nhds (Q.open_target.mem_nhds ht)] with v hv hv'
  simp only [comp_apply,G,P.right_inv hv,Q.right_inv (show ψ v ∈ Q.target from hv')]

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

/-- 命中集上的局部可逆延拓足以使唯一命中方向处于正则集内部。 -/
theorem regular_of_chart {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I8).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {a : ℝ} (d : MetricVolume.Charts (Space 7) G u a) :
    u ∈ e.regularSet hc c p := by
  obtain ⟨K,hk,U,hm,hU⟩ := d.distance_lower hG
  have hi : InjOn G U := by
    intro v hv w hw he
    have h := hU v hv w hw
    rw [he,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have hh := realized hc c p hu hs hG ha hm hi
  obtain ⟨V,hV,hv,ho⟩ := _root_.mem_nhds_iff.mp (inter_mem hm hh)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv.mem_nhds ho] with v h
  have hh' := hV h
  have hn := hv.mem_nhds h
  have hh₁ : hitSet hc c p ∈ 𝓝 v := mem_of_superset hn fun _ h' => (hV h').2.1
  have hc' : ContinuousAt (endpoint hc c p) v :=
    ((polarAt_full hc c p).hit_continuous hc (R:=hitSet hc c p) (X:=endpoint hc c p)
      (fun _ h' => h')).continuousAt hh₁
  have hp := e.expr_smooth hc c p (mem_interior_iff_mem_nhds.mpr hh₁)
  refine ⟨hh'.2.1,hh'.2.2.2,?_⟩
  refine MetricVolume.coord_nonsingular (P:=e.src v) (Q:=e.dst (endpoint hc c p v))
    (e.src_mem v) (e.source_orth v) (e.target_orth _) hc' hp hk ?_
  filter_upwards [hn] with w hw
  rw [← (hV hw).2.2.1,← hh'.2.2.1]
  exact hU w (hV hw).1 v hh'.1

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem regular_of_extension {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {ψ : Space 7 → Space 7} (hd : ContDiffAt ℝ 1 ψ (e.src u u))
    (hn : (fderiv ℝ ψ (e.src u u)).det ≠ 0)
    (ha : ∀ᶠ v in 𝓝[hitSet hc c p] u,
      ψ (e.src u v) = e.dst (endpoint hc c p u) (endpoint hc c p v)) :
    u ∈ e.regularSet hc c p := by
  let Q := e.dst (endpoint hc c p u)
  let L := fderiv ℝ ψ (e.src u u)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt ψ (A : Space 7 →L[ℝ] Space 7) (e.src u u) :=
    hd.hasStrictFDerivAt le_rfl
  have hv := mem_of_mem_nhdsWithin hu ha
  have h₀ : ψ (e.src u u) = Q (endpoint hc c p u) := hv
  have hc' : ContinuousWithinAt (endpoint hc c p) (hitSet hc c p) u :=
    (polarAt_full hc c p).hit_continuous hc (R:=hitSet hc c p) (X:=endpoint hc c p)
      (fun _ h' => h') u hu
  have hq := e.dst_mem (endpoint hc c p u)
  obtain ⟨G,hG,h₁,⟨d⟩⟩ := MetricVolume.branch_chart (F:=endpoint hc c p) (R:=hitSet hc c p)
    (P:=e.src u) (Q:=Q) (e.src_mem u) hq (e.source_orth u) (e.target_orth _)
    ht h₀ ((hc'.tendsto.eventually (eventually_mem_set.mpr (Q.open_source.mem_nhds hq))).and ha)
  exact e.regular_of_chart hc c p hu hs hG h₁ d

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

/-- 命中集可以不是开集。终点微分定理仍给出真正的开集延拓。 -/
theorem branch_exists {u : Dir} (hu : u ∈ hitSet hc c p) :
    ∃ ψ : Space 7 → Space 7, ContDiffAt ℝ 1 ψ (e.src u u) ∧
      ∀ᶠ v in 𝓝[hitSet hc c p] u, ψ (e.src u v) =
        e.dst (endpoint hc c p u) (endpoint hc c p v) := by
  let X := endpoint hc c p
  let P := e.src u
  let W := fun a => (P.symm a : Space 8)
  have hx : ∀ v ∈ hitSet hc c p, Hits (polarAt hc c p).toFlow v (X v) := fun _ hv => hv
  obtain ⟨B,τ,q,_,_,_,_,_,hq,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hx hu
  obtain ⟨T,hT⟩ := e.project (X u)
  have hX := (polarAt_full hc c p).hit_continuous hc hx u hu
  have hl : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 8) := congrArg Subtype.val hl
  have hq' : ContDiffAt ℝ 1 q (W (P u)) := hw.symm ▸ hq
  have h₁ : ContDiffAt ℝ 1 (T ∘ (q ∘ W)) (P u) :=
    T.contDiff.contDiffAt.comp _ (hq'.comp _ (e.smooth u))
  refine ⟨_,h₁,?_⟩
  filter_upwards [he,hX.tendsto.eventually hT,
    mem_nhdsWithin_of_mem_nhds (P.open_source.mem_nhds (e.src_mem u))] with v hv h₁ hv'
  change T (q ((P.symm (P v)):Space 8)) = _
  rw [P.left_inv hv']
  exact (congrArg T hv.2.2).trans h₁.symm

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

theorem regular_iff_branch {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {ψ : Space 7 → Space 7} (hd : ContDiffAt ℝ 1 ψ (e.src u u))
    (ha : ∀ᶠ v in 𝓝[hitSet hc c p] u,
      ψ (e.src u v) = e.dst (endpoint hc c p u) (endpoint hc c p v)) :
    u ∈ e.regularSet hc c p ↔ (fderiv ℝ ψ (e.src u u)).det ≠ 0 := by
  refine ⟨fun h => ?_,fun hn => e.regular_of_extension hc c p hu hs hd hn ha⟩
  have hh : hitSet hc c p ∈ 𝓝 u :=
    mem_of_superset (isOpen_interior.mem_nhds h) (fun _ hv => (interior_subset hv).1)
  rw [nhdsWithin_eq_nhds.mpr hh] at ha
  let P := e.src u
  have ht : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht₁ := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [P.left_inv (e.src_mem u)] at ht₁
  have he : ψ =ᶠ[𝓝 (P u)] e.expr hc c p u := by
    filter_upwards [P.open_target.mem_nhds (P.map_source (e.src_mem u)),ht.eventually ha] with v hv hv'
    change ψ (P (P.symm v)) = _ at hv'
    rw [P.right_inv hv] at hv'
    exact hv'
  rw [he.fderiv_eq]
  exact (interior_subset h).2.2

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

/-- 正则像以外的非极点，有多个最短原像或局部延拓的临界原像。 -/
theorem omitted {x : (I8).boundary M} (hx : x ≠ p)
    (hb : x ∉ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p) :
    ∃ u ∈ hitSet hc c p, endpoint hc c p u = x ∧
      ((∃ v, Hits (polarAt hc c p).toFlow v x ∧ v ≠ u) ∨
        ∃ ψ : Space 7 → Space 7, ContDiffAt ℝ 1 ψ (e.src u u) ∧
          (∀ᶠ v in 𝓝[hitSet hc c p] u, ψ (e.src u v) = e.dst x (endpoint hc c p v)) ∧
          (fderiv ℝ ψ (e.src u u)).det = 0) := by
  obtain ⟨u,_,he⟩ := arrival_exists hc c p x hx
  change endpoint hc c p u = x at he
  have hu : u ∈ hitSet hc c p := hit_of_ne hc c p (u:=u) (he.symm ▸ hx)
  refine ⟨u,hu,he,?_⟩
  by_cases h : ∃ v, Hits (polarAt hc c p).toFlow v x ∧ v ≠ u
  · exact Or.inl h
  have hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u := by
    rw [he]
    exact fun v hv => Classical.byContradiction fun hn => h ⟨v,hv,hn⟩
  obtain ⟨ψ,hd,ha⟩ := e.branch_exists hc c p hu
  refine Or.inr ⟨ψ,hd,by rw [← he]; exact ha,?_⟩
  by_contra hn
  have hm := (e.regular_iff_branch hc c p hu hs hd ha).mpr hn
  rw [← e.directions hc c p] at hm
  exact hb ⟨u,hm,(e.agrees hc c p hm).trans he⟩

end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## CriticalCover -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 固定一张延拓图同时处理附近所有唯一命中的遗漏方向。利用欧氏换元公式和可数覆盖证明相应终点零测。 -/
noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

/-- 局部图不用在每个邻点仍正交，只须在一组开邻域上有固定的距离比较。 -/
theorem lower_in_chart [FiniteDimensional ℝ E]
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    {U : Set X} {V : Set Y} {ψ : E → E} {G : X → Y}
    (hp : Between 2 U P id) (hq : Between 2 V Q id)
    (ho : IsOpen U) (hx : x ∈ U) (hs : x ∈ P.source)
    (hd : ContDiffAt ℝ 1 ψ (P x)) (hn : (fderiv ℝ ψ (P x)).det ≠ 0)
    (ha : ∀ u ∈ U, G u ∈ V ∧ Q (G u) = ψ (P u)) :
    ∃ K : ℝ, 0 < K ∧ ∃ W ∈ 𝓝 x, ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ K * dist (G u) (G v) := by
  let L := fderiv ℝ ψ (P x)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  let B := OpenPartialHomeomorph.refl E
  have hid (z : E) : OrthogonalChart B z := by
    refine ⟨continuousAt_id,fun k hk => ⟨univ,univ_mem,?_⟩⟩
    intro u _ v _
    have h : dist u v ≤ (k:ℝ) * dist u v :=
      le_mul_of_one_le_left dist_nonneg (show (1:ℝ) ≤ k from hk.le)
    exact ⟨h,h⟩
  let d : Charts E ψ (P x) |L.det| :=
    ⟨B,B,A,mem_univ _,mem_univ _,hid _,hid _,hd.hasStrictFDerivAt le_rfl,rfl⟩
  obtain ⟨k,hk,W,hw,hW⟩ := d.distance_lower hd.continuousAt
  refine ⟨2*(k*2),by positivity,_,inter_mem (ho.mem_nhds hx)
    ((P.continuousAt hs).preimage_mem_nhds hw),?_⟩
  intro u hu v hv
  have h₁ := (hp u hu.1 v hv.1).2
  have h₂ := (hq _ (ha u hu.1).1 _ (ha v hv.1).1).1
  rw [(ha u hu.1).2,(ha v hv.1).2] at h₂
  simp only [id_eq,NNReal.coe_ofNat,mul_assoc] at h₁ h₂ ⊢
  have h₃ := (hW (P u) hu.2 (P v) hv.2).trans (mul_le_mul_of_nonneg_left h₂ hk.le)
  exact h₁.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

open TopologicalSpace
omit [MetricSpace Y] in
theorem null_image_of_local [SecondCountableTopology X] [MeasurableSpace Y]
    {μ : Measure Y} (h : ∀ x ∈ R, ∃ U ∈ 𝓝 x, μ (F '' (R ∩ U)) = 0) :
    μ (F '' R) = 0 := by
  choose U hu hl using (fun x : R => h x x.property)
  let W := fun x : R => interior (U x)
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable W (fun _ => isOpen_interior)
  have hs : F '' R ⊆ ⋃ i ∈ T, F '' (R ∩ U i) := by
    rintro _ ⟨x,hx,rfl⟩
    have hm : x ∈ ⋃ i ∈ T, W i := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨i,hi,x,⟨hx,interior_subset hx'⟩,rfl⟩
  exact measure_mono_null hs ((measure_biUnion_null_iff hT).mpr fun i _ => hl i)

omit [MetricSpace X] in
theorem null_in_chart [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (he : finrank ℝ E = m)
    {P : X → E} {Q : Y → E} {ψ : E → E} {V : Set Y}
    (hq : Between 2 V Q id) (ha : ∀ u ∈ R, F u ∈ V ∧ Q (F u) = ψ (P u))
    (hd : ∀ u ∈ R, ContDiffAt ℝ 1 ψ (P u) ∧ (fderiv ℝ ψ (P u)).det = 0) :
    μH[(m:ℝ)] (F '' R) = 0 := by
  haveI : (μH[(m:ℝ)] : Measure E).IsAddHaarMeasure := by rw [← he]; infer_instance
  have hl : μH[(m:ℝ)] (ψ '' (P '' R)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f':=fderiv ℝ ψ)
    · rintro _ ⟨u,hu,rfl⟩
      exact ((hd u hu).1.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    · rintro _ ⟨u,hu,rfl⟩
      exact (hd u hu).2
  have hb : ∀ x ∈ R, ∀ y ∈ R, dist (F x) (F y) ≤ (↑(2:ℝ≥0):ℝ) * dist ((ψ ∘ P) x) ((ψ ∘ P) y) := by
    intro x hx y hy
    have ht := (hq _ (ha x hx).1 _ (ha y hy).1).2
    rw [(ha x hx).2,(ha y hy).2] at ht
    exact ht
  have h := compare (m:=m) hb
  rw [image_comp,hl,mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 710000
open Set MeasureTheory Function Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff
namespace BoundaryArea.MetricVolume

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → Y} {w : X → ℝ} {R : Set X} {x : X} {a : ℝ}

theorem null_bad_patch [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (he : finrank ℝ E = m)
    {S : Set X} (hs : S ⊆ R) (hx : x ∈ S) (hc : ContinuousWithinAt F R x)
    {P : OpenPartialHomeomorph X E} {Q : OpenPartialHomeomorph Y E}
    (hm : x ∈ P.source) (hn : F x ∈ Q.source)
    (hp : OrthogonalChart P x) (hq : OrthogonalChart Q (F x))
    {ψ : E → E} (hd : ContDiffAt ℝ 1 ψ (P x))
    (ha : ∀ᶠ u in 𝓝[R] x, ψ (P u) = Q (F u))
    (bad : ∀ v ∈ S, ∀ G : X → Y, ContinuousAt G v → G =ᶠ[𝓝[R] v] F →
      ∀ K : ℝ, 0 < K → ∀ W ∈ 𝓝 v,
        (∀ y ∈ W, ∀ z ∈ W, dist y z ≤ K * dist (G y) (G z)) → False) :
    ∃ U ∈ 𝓝 x, μH[(m:ℝ)] (F '' (S ∩ U)) = 0 := by
  obtain ⟨A,hA,hP⟩ := hp.2 2 (by norm_num)
  obtain ⟨V,hV,hQ⟩ := hq.2 2 (by norm_num)
  let G := Q.symm ∘ ψ ∘ P
  have h₀ : ψ (P x) = Q (F x) := by
    have h := mem_of_mem_nhdsWithin (hs hx) ha
    exact h
  have htx : ψ (P x) ∈ Q.target := h₀.symm ▸ Q.map_source hn
  have hG : ContinuousAt G x :=
    ((Q.continuousAt_symm htx).comp hd.continuousAt).comp hp.1
  have hx' : G x = F x := by simp only [G,comp_apply,h₀,Q.left_inv hn]
  have h₁ : ∀ᶠ v in 𝓝 x, v ∈ R → G v = F v := by
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [ha,hc.preimage_mem_nhdsWithin (Q.open_source.mem_nhds hn)] with v hv hv'
    simp only [G,comp_apply,hv,Q.left_inv hv']
  have h₂ : ∀ᶠ v in 𝓝 x, v ∈ A ∧ v ∈ P.source ∧ ψ (P v) ∈ Q.target ∧
      G v ∈ V ∧ ContDiffAt ℝ 1 ψ (P v) ∧ (v ∈ R → G v = F v) := by
    filter_upwards [hA,P.open_source.mem_nhds hm,
      (hd.continuousAt.comp hp.1).preimage_mem_nhds (Q.open_target.mem_nhds htx),
      hG.preimage_mem_nhds (show V ∈ 𝓝 (G x) by rwa [hx']),
      hp.1.eventually (hd.eventually (by norm_num)),h₁] with v a b d f g l
    exact ⟨a,b,d,f,g,l⟩
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp h₂
  have h₃ (u : X) (hu : u ∈ U) : G u ∈ V ∧ Q (G u) = ψ (P u) :=
    ⟨(hU hu).2.2.2.1,Q.right_inv (hU hu).2.2.1⟩
  refine ⟨U,ho.mem_nhds hu,null_in_chart he (P:=P) (ψ:=ψ) hQ ?_ ?_⟩
  · intro u h
    rw [← (hU h.2).2.2.2.2.2 (hs h.1)]
    exact h₃ u h.2
  intro v hv
  have hv₀ := hU hv.2
  have hv₁ := hv₀.2.2.2.2.1
  refine ⟨hv₁,?_⟩
  by_contra hdet
  obtain ⟨k,hk,W,hw,hW⟩ := lower_in_chart (P:=P) (Q:=Q) (G:=G) (U:=U)
    (fun _ hy _ hz => hP _ (hU hy).1 _ (hU hz).1) hQ ho hv.2 hv₀.2.1 hv₁ hdet h₃
  apply bad v hv.1 G _ _ k hk W hw hW
  · exact ((Q.continuousAt_symm hv₀.2.2.1).comp hv₁.continuousAt).comp (P.continuousAt hv₀.2.1)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv.2),self_mem_nhdsWithin] with y hy hy'
    exact (hU hy).2.2.2.2.2 hy'

end BoundaryArea.MetricVolume
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

/-- 使用延拓在邻域内的统一距离下界足以使唯一命中方向处于正则集内部。 -/
theorem regular_of_lower {u : Dir} (hu : u ∈ hitSet hc c p)
    (hs : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u)
    {G : Dir → (I8).boundary M} (hG : ContinuousAt G u)
    (ha : G =ᶠ[𝓝[hitSet hc c p] u] endpoint hc c p)
    {K : ℝ} (hk : 0 < K) {U : Set Dir} (hm : U ∈ 𝓝 u)
    (hU : ∀ v ∈ U, ∀ w ∈ U, dist v w ≤ K * dist (G v) (G w)) :
    u ∈ e.regularSet hc c p := by
  have hi : InjOn G U := by
    intro v hv w hw he
    have h := hU v hv w hw
    rw [he,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have hh := realized hc c p hu hs hG ha hm hi
  obtain ⟨V,hV,hv,ho⟩ := _root_.mem_nhds_iff.mp (inter_mem hm hh)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv.mem_nhds ho] with v h
  have hh' := hV h
  have hn := hv.mem_nhds h
  have hh₁ : hitSet hc c p ∈ 𝓝 v := mem_of_superset hn fun _ h' => (hV h').2.1
  have hc' : ContinuousAt (endpoint hc c p) v :=
    ((polarAt_full hc c p).hit_continuous hc (R:=hitSet hc c p) (X:=endpoint hc c p)
      (fun _ h' => h')).continuousAt hh₁
  have hp := e.expr_smooth hc c p (mem_interior_iff_mem_nhds.mpr hh₁)
  refine ⟨hh'.2.1,hh'.2.2.2,?_⟩
  refine MetricVolume.coord_nonsingular (P:=e.src v) (Q:=e.dst (endpoint hc c p v))
    (e.src_mem v) (e.source_orth v) (e.target_orth _) hc' hp hk ?_
  filter_upwards [hn] with w hw
  rw [← (hV hw).2.2.1,← hh'.2.2.1]
  exact hU w (hV hw).1 v hh'.1

end ExitCoordinates
end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]
  {hc : (height8.boundaryForm M).lower 1}

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

def missed : Set Dir := {u | u ∈ hitSet hc c p ∧
    (∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u) ∧
    u ∉ e.regularSet hc c p}

variable [MeasurableSpace M] [BorelSpace M]

theorem critical_null :
    μH[(7:ℝ)] (endpoint hc c p '' e.missed hc c p) = 0 := by
  have he : Module.finrank ℝ (Space 7) = 7 := by simp [Space]
  have hc' : ContinuousOn (endpoint hc c p) (hitSet hc c p) :=
    (polarAt_full hc c p).hit_continuous hc (fun _ hv => hv)
  apply MetricVolume.null_image_of_local
  intro u hu
  obtain ⟨ψ,hd,ha⟩ := e.branch_exists hc c p hu.1
  have ht := MetricVolume.null_bad_patch he (P:=e.src u) (Q:=e.dst (endpoint hc c p u))
    (S:=e.missed hc c p) (fun _ h => h.1) hu (hc' u hu.1)
    (e.src_mem u) (e.dst_mem _) (e.source_orth u) (e.target_orth _) hd ha
    (fun v hv _ hG h₁ k hk W hw hW => hv.2.2 (e.regular_of_lower hc c p hv.1 hv.2.1 hG h₁ hk hw hW))
  simpa using ht

theorem full_of_unique
    (h : ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)),
      {u : Dir | Hits (polarAt hc c p).toFlow u x}.Subsingleton) :
    ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)),
      x ∈ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p := by
  haveI := Measure.noAtoms_hausdorff (X:=((I8).boundary M)) (show (0:ℝ) < 7 by norm_num)
  have h₀ : ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)), x ≠ p := by
    rw [ae_iff]; simp
  have h₁ : ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)),
      x ∉ endpoint hc c p '' e.missed hc c p := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using e.critical_null hc c p
  filter_upwards [h,h₀,h₁] with x hs hx hn
  obtain ⟨u,_,he⟩ := arrival_exists hc c p x hx
  change endpoint hc c p u = x at he
  have hu : u ∈ hitSet hc c p := hit_of_ne hc c p (u:=u) (he.symm ▸ hx)
  have hs' : ∀ v, Hits (polarAt hc c p).toFlow v (endpoint hc c p u) → v = u := by
    have hm : Hits (polarAt hc c p).toFlow u x := he ▸ (show Hits _ u (endpoint hc c p u) from hu)
    rw [he]
    exact fun _ hv => hs hv hm
  have hm : u ∈ e.regularSet hc c p := by
    by_contra hq
    exact hn ⟨u,⟨hu,hs',hq⟩,he⟩
  rw [← e.directions hc c p] at hm
  exact ⟨u,hm,(e.agrees hc c p hm).trans he⟩

end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## TerminalMetric -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 缩短最短弦一小段，在半空间中以线段补回，识别边界距离导数与末端单位速度。 -/
noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

theorem chord_estimate (he : EqOn g (metricIn I x) (range I))
    (hg : MetricAt g (extChartAt I x x)) {b d : ℝ → E} {w a : E}
    (hb : HasDerivAt b w 0) (hd : HasDerivAt d a 0)
    (hb₀ : b 0 = extChartAt I x x) (hd₀ : d 0 = extChartAt I x x)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), b t ∈ range I ∧ d t ∈ range I)
    {D : ℝ} (hp : 0 < D) (hs : g (extChartAt I x x) (a-w) (a-w) < D^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dist ((extChartAt I x).symm (b t))
      ((extChartAt I x).symm (d t)) ≤ t * D := by
  let φ := extChartAt I x
  let q := φ x
  let r := fun t : ℝ => t⁻¹ • (d t-b t)
  have hl : Tendsto r (𝓝[>] 0) (𝓝 (a-w)) := by
    simpa only [Pi.sub_apply,zero_add,hd₀,hb₀,sub_self,sub_zero] using
      (hd.sub hb).tendsto_slope_zero_right
  let f := fun z : E × E => g z.1 z.2 z.2
  have hc : ContinuousAt f (q,a-w) :=
    ((hg.smooth.continuousAt.comp (f:=fun z : E × E => z.1) (x:=(q,a-w)) continuousAt_fst).clm_apply continuousAt_snd).clm_apply
      continuousAt_snd
  obtain ⟨ε,hε,hε'⟩ := eventually_nhds_iff_ball.mp (hc.eventually (gt_mem_nhds hs))
  obtain ⟨δ,hδ,hφ⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I:=I) x)
  let A := ball q (min ε δ) ∩ range I
  have hA : Convex ℝ A := (convex_ball _ _).inter I.convex_range
  have ht : Tendsto b (𝓝[>] 0) (𝓝 q) := by
    unfold q φ; rw [← hb₀]; exact hb.continuousAt.continuousWithinAt
  have ht' : Tendsto d (𝓝[>] 0) (𝓝 q) := by
    unfold q φ; rw [← hd₀]; exact hd.continuousAt.continuousWithinAt
  have hm := ball_mem_nhds q (lt_min hε hδ)
  filter_upwards [self_mem_nhdsWithin,hr,ht.eventually (eventually_mem_set.mpr hm),
    ht'.eventually (eventually_mem_set.mpr hm),hl.eventually
      (eventually_mem_set.mpr (ball_mem_nhds _ hε))] with t ht₀ h₁ h₂ h₃ h₄
  have ht₁ : 0 < t := ht₀
  let z := fun s : ℝ => s • (d t-b t) + b t
  have hz (s) (hs : s ∈ Icc 0 1) : z s ∈ A := by
    rw [show z s = AffineMap.lineMap (b t) (d t) s from (AffineMap.lineMap_apply_module' _ _ _).symm]
    exact hA.lineMap_mem ⟨h₂,h₁.1⟩ ⟨h₃,h₁.2⟩ hs
  have h₅ : MapsTo z (Icc 0 1) φ.target := fun s h =>
    hφ ⟨ball_subset_ball (min_le_right ε δ) (hz s h).1,(hz s h).2⟩
  have h₆ : ContDiffOn ℝ 1 z (Icc 0 1) :=
    ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
  have h₈ : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I x (z s) (deriv z s) (deriv z s) ≤ (t*D)^2 := by
    intro s hs'
    have hv := hz s (Ioo_subset_Icc_self hs')
    have hdist := ball_subset_ball (min_le_left ε δ) hv.1
    have hmem : (z s,r t) ∈ ball (q,a-w) ε := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp hdist,mem_ball.mp h₄⟩
    have hbound : g (z s) (r t) (r t) < D^2 := hε' _ hmem
    have hder : deriv z s = t • r t := by
      have he' : HasDerivAt z (d t-b t) s := by
        simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (d t-b t)).add_const (b t))
      rw [he'.deriv,show t • r t = d t-b t from smul_inv_smul₀ ht₁.ne' _]
    rw [← he hv.2,hder,map_smul (g (z s)) t (r t),ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,
      smul_eq_mul,mul_pow,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hbound.le (sq_nonneg _)
  have h₈ := travel_bound (mul_pos ht₁ hp).le h₆ h₅ h₈
  simpa only [z,zero_smul,zero_add,one_smul,sub_add_cancel] using h₈

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

theorem upper_square {A B : ℝ} (ha : 0 < A)
    (hh : ∀ D : ℝ, 0 < D → B < D^2 → A ≤ D) : A^2 ≤ B := by
  by_contra! hb
  have ht : Tendsto (fun D : ℝ => D^2) (𝓝[<] A) (𝓝 (A^2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  obtain ⟨D,hD,hp,hq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((eventually_gt_nhds ha |>.filter_mono nhdsWithin_le_nhds).and (ht.eventually (lt_mem_nhds hb)))).exists
  exact (not_le.mpr (show D < A from hD)) (hh D hp hq)

theorem tangent_upper {A : E →L[ℝ] ℝ} {G : Form E} (hg : Positive G)
    {w a : E} (hw : G w w = 1)
    (hh : ∀ s D : ℝ, 0 < D → G (s • a - w) (s • a - w) < D^2 → 1 + s * A a ≤ D) :
    A a ≤ -G w a := by
  have ht : Tendsto (fun s : ℝ => 1+s*A a) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const (A a)).const_add 1
  have hh' : Tendsto (fun s : ℝ => s * (G a a - (A a)^2)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul_const (G a a - (A a)^2)
  have he : 2 * (A a + G w a) ≤ 0 := by
    apply ge_of_tendsto hh'
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds one_pos)] with s hs hp
    have h := upper_square hp (hh s)
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hw,hg.symm a w] at h
    apply le_of_mul_le_mul_left _ (show 0 < s from hs)
    nlinarith only [h]
  linarith

theorem inward_unique {G : Form E} (hg : Positive G)
    {h : E →L[ℝ] ℝ} {u v : E} (hu : G u u = 1) (hv : G v v = 1)
    (hu' : 0 < h u) (hv' : 0 < h v) (ht : ∀ a, h a = 0 → G u a = G v a) : u = v := by
  let k := h (u-v) / h (u+v)
  have hp : 0 < h (u+v) := by rw [map_add]; exact add_pos hu' hv'
  have hz : h ((u-v)-k • (u+v)) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show k = _ from (rfl : k = h (u-v) / h (u+v)),div_mul_cancel₀ _ hp.ne',sub_self]
  have ho : G (u-v) (u+v) = 0 := by
    simp only [map_sub,ContinuousLinearMap.sub_apply,map_add,hu,hv,hg.symm v u]
    ring
  have he : G (u-v) ((u-v)-k • (u+v)) = 0 := by
    rw [map_sub G,ContinuousLinearMap.sub_apply,ht _ hz,sub_self]
  rw [map_sub (G (u-v)),map_smul,ho,smul_zero,sub_zero] at he
  by_contra hne
  exact (hg.pos _ (sub_ne_zero.mpr hne)).ne' he

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

/-- 在边界距离可微的点，用缩短一段再沿图中直线补回的路径比较方向导数。 -/
theorem terminal_derivative {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I x) (range I))
    (hg : MetricAt g (extChartAt I x x))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I x x) = 0)
    {b : ℝ → E} {w : E} (hb : HasDerivAt b w 0) (hb₀ : b 0 = extChartAt I x x)
    (hw : g (extChartAt I x x) w w = 1)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), b t ∈ range I ∧
      dist p ((extChartAt I x).symm (b t)) = dist p x - t)
    {A : E →L[ℝ] ℝ} (hd : HasFDerivWithinAt
      (fun z => dist p ((extChartAt I x).symm z)) A {z | h z = 0} (extChartAt I x x)) :
    ∀ a, h a = 0 → A a = -g (extChartAt I x x) w a := by
  let φ := extChartAt I x
  let q := φ x
  have haux (a : E) (ha : h a = 0) : A a ≤ -g q w a := by
    refine tangent_upper hg.pos hw ?_
    intro s D hp hD
    let d := fun t : ℝ => t • (s • a) + q
    have h₀ : d 0 = q := by simp [d]
    have ht : HasDerivAt d (s • a) 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (s • a)).add_const q)
    have hz (t : ℝ) : h (d t) = 0 := by
      have hq : h q = 0 := hx
      simp only [d,map_add,map_smul,ha,hq,smul_zero,zero_add]
    have h₁ := chord_estimate he hg hb ht hb₀ h₀
      (hs.mono fun t ht' => ⟨ht'.1,by rw [hr]; exact (hz t).ge⟩) hp hD
    have hd' : HasFDerivWithinAt (fun z => dist p (φ.symm z)) A {z | h z = 0} (d 0) := by
      rw [h₀]; exact hd
    have h₂ := hd'.comp_hasDerivAt (f:=d) 0 ht (Eventually.of_forall hz)
    have h₃ : Tendsto (fun t : ℝ => t⁻¹ * (dist p (φ.symm (d t)) - dist p x))
        (𝓝[>] 0) (𝓝 (s * A a)) := by
      have heq : φ.symm (d 0) = x := by rw [h₀]; exact φ.left_inv (mem_extChartAt_source _)
      simpa only [Function.comp_apply,zero_add,heq,map_smul,smul_eq_mul] using
        h₂.tendsto_slope_zero_right
    apply le_of_tendsto (h₃.const_add 1)
    filter_upwards [self_mem_nhdsWithin,hs,h₁] with t ht' h₄ h₅
    have ht₀ : 0 < t := ht'
    rw [← le_sub_iff_add_le',inv_mul_le_iff₀ ht₀]
    have h₆ := dist_triangle p (φ.symm (b t)) (φ.symm (d t))
    have h₇ : dist p (φ.symm (b t)) = dist p x - t := h₄.2
    have h₈ : dist (φ.symm (b t)) (φ.symm (d t)) ≤ t * D := h₅
    linarith only [h₆,h₇,h₈]
  intro a ha
  refine le_antisymm (haux a ha) ?_
  have he' := haux (-a) (by rw [map_neg,ha,neg_zero])
  rw [map_neg,map_neg,neg_neg] at he'
  exact neg_le.mp he'

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

variable [FiniteDimensional ℝ E]

theorem NormalDisk.last_direction (d : NormalDisk g (extChartAt I x x))
    {h : E →L[ℝ] ℝ} (he : EqOn g (metricIn I x) (range I))
    (hg : ContDiffAt ℝ 3 g (extChartAt I x x))
    (hr : range I = {z | 0 ≤ h z}) (hx : h (extChartAt I x x) = 0)
    (hb : Bent g h (extChartAt I x x))
    {γ : ℝ → M} {l : ℝ} (hl : 0 < l) (hu : UnitSegment γ l) (h₀ : γ 0 = x) (h₁ : γ l = p)
    (A : E →L[ℝ] ℝ) (hd : HasFDerivWithinAt
      (fun z => dist p ((extChartAt I x).symm z)) A {z | h z = 0} (extChartAt I x x)) :
    ∃ w : E, g (extChartAt I x x) w w = 1 ∧ 0 < h w ∧
      (∀ a, h a = 0 → A a = -g (extChartAt I x x) w a) ∧
      γ =ᶠ[𝓝[≥] (0:ℝ)] (extChartAt I x).symm ∘ radial d.e w ∧
      (extChartAt I x ∘ γ) =ᶠ[𝓝[≥] (0:ℝ)] radial d.e w ∧
      HasDerivAt (radial d.e w) w 0 ∧ radial d.e w 0 = extChartAt I x x := by
  obtain ⟨r,hr',ht⟩ := d.start_ray he hg hr hx hb
  let a := min l r
  have ha := lt_min hl hr'
  have hm : a ≤ l := min_le_left _ _
  obtain ⟨w,hw,hp,hw'⟩ := ht a ⟨ha,min_le_right _ _⟩ γ
    (fun s hs t ht => hu s ⟨hs.1,hs.2.trans hm⟩ t ⟨ht.1,ht.2.trans hm⟩) h₀
  let φ := extChartAt I x
  have heq (t : ℝ) (h : t ∈ Icc 0 a) : γ t = φ.symm (radial d.e w t) := by
    have hh : φ (γ t) = radial d.e w t := (hw' t h).2
    rw [← hh,φ.left_inv (hw' t h).1]
  have hv : HasDerivAt (radial d.e w) w 0 := by
    have h₁ : DifferentiableAt ℝ d.e ((0:ℝ) • w) := by
      rw [zero_smul]; exact d.smooth.differentiableAt (by norm_num)
    have h₂ := radial_deriv h₁
    rwa [(d.begins w).2] at h₂
  have hz : radial d.e w 0 = φ x := by
    change d.e ((0:ℝ) • w) = _
    rw [zero_smul]; exact d.germ.origin
  refine ⟨w,hw,hp,?_,?_,?_,hv,hz⟩
  · refine terminal_derivative he d.metric hr hx hv hz hw ?_ hd
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht₀ ht₁
    have ht₂ : t ∈ Icc 0 a := ⟨le_of_lt ht₀,le_of_lt ht₁⟩
    refine ⟨?_,?_⟩
    · change d.e (t • w) ∈ range I
      rw [← (hw' t ht₂).2]
      exact mem_range_self _
    · change dist p (φ.symm (radial d.e w t)) = _
      rw [← heq t ht₂,← h₀,← h₁,hu l ⟨hl.le,le_rfl⟩ t ⟨ht₂.1,ht₂.2.trans hm⟩,
        hu l ⟨hl.le,le_rfl⟩ 0 ⟨le_rfl,hl.le⟩,sub_zero,abs_of_pos hl,
        abs_of_nonneg (sub_nonneg.mpr (ht₂.2.trans hm))]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht₀ ht₁
    exact heq t ⟨ht₀,le_of_lt ht₁⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht₀ ht₁
    exact (hw' t ⟨ht₀,le_of_lt ht₁⟩).2

end BoundaryArea.LC
end
end

/-! ## FullCoverage -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 由边界距离的 Rademacher 定理和测地线唯一性得到多值零测，再合并单值临界值的零测性。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : M} {x q : (I8).boundary M}

local instance distWallOne : IsManifold I8 1 M := IsManifold.of_le (n:=3) (by norm_num)

local instance distWallTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

def WallDiff (p : M) (x : (I8).boundary M) : Prop :=
  DifferentiableWithinAt ℝ (fun y => dist p ((extChartAt I8 (x:M)).symm y))
    {y | height8.h y = 0} (extChartAt I8 (x:M) (x:M))

omit [IsRiemannianManifold I8 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem wallDiff_of_chart (h : (x:M) ∈ (extChartAt I8 (q:M)).source)
    (hd : DifferentiableAt ℝ (fun a => dist p ((extChartAt I8 (q:M)).symm (wall a)))
      (projectWall (extChartAt I8 (q:M) (x:M)))) : WallDiff p x := by
  let φ := extChartAt I8 (x:M)
  let ψ := extChartAt I8 (q:M)
  let S := {y | height8.h y = 0}
  let T := projectWall ∘ ψ ∘ φ.symm
  have hs : S ⊆ range I8 := by
    rw [height8.model]; exact fun _ hy => le_of_eq (Eq.symm hy)
  have hx : (x:M) ∈ φ.source := mem_extChartAt_source _
  have h₁ : DifferentiableWithinAt ℝ T S (φ x) :=
    projectWall.differentiableAt.comp_differentiableWithinAt _
      (((change_smooth hx h).differentiableWithinAt (by norm_num)).mono hs)
  have he : T (φ x) = projectWall (ψ x) := by
    simp only [T,Function.comp_apply,φ.left_inv hx]
  rw [← show T (φ x) = projectWall (extChartAt I8 (q:M) (x:M)) from he] at hd
  have hk : ∀ᶠ z in 𝓝[S] (φ x), dist p (φ.symm z) = dist p (ψ.symm (wall (T z))) := by
    have ht : φ.target ∈ 𝓝[S] (φ x) :=
      nhdsWithin_mono _ hs (extChartAt_target_mem_nhdsWithin (I:=I8) (x:M))
    have h₂ : ContinuousWithinAt φ.symm S (φ x) :=
      (continuousOn_extChartAt_symm (I:=I8) (x:M) _ (φ.map_source hx)).mono_of_mem_nhdsWithin ht
    have h₃ : ψ.source ∈ 𝓝 (φ.symm (φ x)) := by
      rw [φ.left_inv hx]; exact extChartAt_source_mem_nhds' h
    filter_upwards [self_mem_nhdsWithin,ht,h₂.preimage_mem_nhdsWithin h₃] with z hz hz' hq
    have hb : φ.symm z ∈ (I8).boundary M := by
      apply (wall_chart (φ.map_target hz')).mpr
      change φ (φ.symm z) 0 = 0
      rw [φ.right_inv hz']; exact hz
    have h₄ : ψ (φ.symm z) 0 = 0 := (wall_chart (show φ.symm z ∈ ψ.source from hq)).mp hb
    simp only [T,Function.comp_apply,wall_project h₄,ψ.left_inv hq]
  have hm : φ x ∈ S := height8.zero_height x
  have h₄ := mem_of_mem_nhdsWithin hm hk
  exact (hd.comp_differentiableWithinAt _ h₁).congr_of_eventuallyEq hk h₄

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Metric Manifold Bundle
open scoped NNReal Manifold
namespace BoundaryArea.Eight
open Intrinsic Rigidity
local notation "H8" => EuclideanHalfSpace 8
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace H8 M] [IsManifold I8 1 M]

variable [RiemannianBundle (fun x : M => TangentSpace I8 x)]
    [IsRiemannianManifold I8 M]
    [hsmooth : IsContMDiffRiemannianBundle I8 2 (Space 8) (fun x : M => TangentSpace I8 x)]

theorem differentiable_patch (p : (I8).boundary M) :
    ∃ (U : Set (Space 7)) (j : Space 7 → (I8).boundary M) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ j '' U ∈ 𝓝 p ∧
        ∀ z ∈ U, (j z:M) = (extChartAt I8 (p:M)).symm (wall z) ∧
          (j z:M) ∈ (extChartAt I8 (p:M)).source ∧ extChartAt I8 (p:M) (j z:M) = wall z := by
  classical
  haveI : IsContinuousRiemannianBundle (Space 8) (fun x : M => TangentSpace I8 x) := by
    obtain ⟨g,hg,hi⟩ := hsmooth.exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  let φ := extChartAt I8 (p:M)
  obtain ⟨r,hr,K,ht,hK⟩ := chart_lipschitz I8 (p:M)
  let q := projectWall (φ (p:M))
  let U := wall ⁻¹' ball (φ (p:M)) r ∩ ball q 1
  have ho : IsOpen U := (isOpen_ball.preimage wall.continuous).inter isOpen_ball
  have hz : φ (p:M) 0 = 0 := (wall_chart (mem_extChartAt_source (p:M))).mp p.property
  have hq : q ∈ U := by
    refine ⟨?_,mem_ball_self one_pos⟩
    change wall (projectWall (φ (p:M))) ∈ ball (φ (p:M)) r
    rw [wall_project hz]
    exact mem_ball_self hr
  have hU {u : Space 7} (hu : u ∈ U) :
      wall u ∈ ball (φ (p:M)) r ∩ range I8 := ⟨hu.1,wall_range u⟩
  have hbd (u : Space 7) (hu : u ∈ U) : φ.symm (wall u) ∈ (I8).boundary M := by
    have h₀ : wall u ∈ φ.target := ht (hU hu)
    apply (wall_chart (φ.map_target h₀)).mpr
    change φ (φ.symm (wall u)) 0 = 0
    rw [φ.right_inv h₀,wall_zero]
  let j : Space 7 → (I8).boundary M := fun u =>
    if hu : u ∈ U then ⟨φ.symm (wall u),hbd u hu⟩ else p
  have hj {u : Space 7} (hu : u ∈ U) : (j u:M) = φ.symm (wall u) := by
    simp only [j,dif_pos hu]
  refine ⟨U,j,K * ‖wall‖₊,?_,ho,?_,?_⟩
  · intro u hu v hv
    change edist (j u:M) (j v:M) ≤ _
    rw [hj hu,hj hv,ENNReal.coe_mul, mul_assoc]
    exact (hK (hU hu) (hU hv)).trans (mul_le_mul_of_nonneg_left (wall.lipschitz u v) (by positivity))
  · have hφ : ContinuousAt (fun x : (I8).boundary M => φ (x:M)) p :=
      (continuousAt_extChartAt (I:=I8) (p:M)).comp continuous_subtype_val.continuousAt
    have hproj : ContinuousAt (fun x : (I8).boundary M => projectWall (φ (x:M))) p :=
      projectWall.continuous.continuousAt.comp hφ
    have hn : ∀ᶠ x : (I8).boundary M in 𝓝 p, (x:M) ∈ φ.source :=
      continuous_subtype_val.continuousAt.eventually
        (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I8) (p:M)))
    filter_upwards [hn,hproj.preimage_mem_nhds (ho.mem_nhds hq)] with x hx hy
    refine ⟨_,hy,Subtype.ext ?_⟩
    have he : φ (x:M) 0 = 0 := (wall_chart hx).mp x.property
    rw [hj hy,wall_project he,φ.left_inv hx]

  intro z hz'
  have hm := ht (hU hz')
  refine ⟨hj hz',?_,?_⟩
  · rw [hj hz']; exact φ.map_target hm
  · rw [hj hz']; exact φ.right_inv hm

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : M} {x q : (I8).boundary M}

local instance aeWallOne : IsManifold I8 1 M := IsManifold.of_le (n:=3) (by norm_num)

local instance aeWallTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem ae_wallDiff [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (p : M) :
    ∀ᵐ y ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)), WallDiff p y := by
  haveI : (μH[(7:ℝ)] : Measure (Space 7)).IsAddHaarMeasure := by
    simpa [Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space 7):ℝ)] : Measure (Space 7)).IsAddHaarMeasure)
  rw [ae_iff,← image_id (s:={y | ¬ WallDiff p y})]
  apply MetricVolume.null_image_of_local
  intro q _
  obtain ⟨U,j,K,hl,ho,hn,hj⟩ := differentiable_patch q
  let f := fun a => dist p ((extChartAt I8 (q:M)).symm (wall a))
  have hf : LipschitzOnWith K f U := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    change dist (dist p ((extChartAt I8 (q:M)).symm (wall a)))
      (dist p ((extChartAt I8 (q:M)).symm (wall b))) ≤ (K:ℝ) * dist a b
    rw [← (hj a ha).1,← (hj b hb).1]
    exact (dist_dist_dist_le_right p (j a:M) (j b:M)).trans (hl.dist_le_mul a ha b hb)
  have ht : ∀ᵐ a ∂μH[(7:ℝ)], a ∈ U → DifferentiableWithinAt ℝ f U a :=
    hf.ae_differentiableWithinAt_of_mem_of_real
  have hfull : ∀ᵐ y ∂μH[(7:ℝ)], y ∈ j '' U → WallDiff p y := by
    apply null_on_image (P:=WallDiff p) (d:=(7:ℝ)) (by norm_num) hl
    filter_upwards [ht] with a ha hmem
    apply wallDiff_of_chart (q:=q) (hj a hmem).2.1
    rw [(hj a hmem).2.2]
    have he : projectWall (wall a) = a := by ext i; rfl
    rw [he]
    exact (ha hmem).differentiableAt (ho.mem_nhds hmem)
  refine ⟨_,hn,?_⟩
  rw [image_id]
  apply measure_mono_null _ (ae_iff.mp hfull)
  intro y hy
  exact fun (h : y ∈ j '' U → WallDiff p y) => hy.1 (h hy.2)

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {u v : Dir}

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] in
theorem FullPolar.initial_inj (k : FullPolar c A) {l : ℝ} (hl : 0 < l)
    (hu : l • (u:Space 8) ∈ A.toFlow.D) (hv : l • (v:Space 8) ∈ A.toFlow.D)
    (h : ∀ t ∈ Icc 0 l, A.F (t • (u:Space 8)) = A.F (t • (v:Space 8))) : u = v := by
  obtain ⟨f,r,hd,hF,_⟩ := k.localDisk
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp hF.near
  let t := min ε l / 2
  have ht : 0 < t := half_pos (lt_min hε hl)
  have ht' : t < min ε l := half_lt_self (lt_min hε hl)
  have htl : t ≤ l := (ht'.trans_le (min_le_right _ _)).le
  have hm (w : Dir) (hw : l • (w:Space 8) ∈ A.toFlow.D) : t • (w:Space 8) ∈ f.T := by
    apply hb
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul,Angle.unit,Real.norm_of_nonneg ht.le,mul_one]
      exact ht'.trans_le (min_le_left _ _)
    have h₁ := A.toFlow.star _ hw.1 (t/l) ⟨div_nonneg ht.le hl.le,(div_le_one hl).mpr htl⟩
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at h₁
  have ht₁ := h t ⟨ht.le,htl⟩
  rw [hF.agrees (hm u hu),hF.agrees (hm v hv)] at ht₁
  have eq := hd.2.2.1.injOn (hm u hu) (hm v hv) ht₁
  exact Subtype.ext (smul_right_injective (Space 8) ht.ne' eq)

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {u v : Dir}

theorem FullPolar.unique_of_diff (k : FullPolar c A) (hc : (height8.boundaryForm M).lower 1)
    (hx : WallDiff (p:M) x) (hu : Hits A.toFlow u x) (hv : Hits A.toFlow v x) : u = v := by
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (extChartAt I8 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  let l := dist (p:M) (x:M)
  let β := fun (θ : Dir) (s : ℝ) => A.F ((l-s) • (θ:Space 8))
  have hl : 0 < l := hu.1
  have hseg (θ : Dir) (hθ : Hits A.toFlow θ x) : UnitSegment (β θ) l :=
    hθ.unit.backwards le_rfl le_rfl
  have h₀ (θ : Dir) (hθ : Hits A.toFlow θ x) : β θ 0 = (x:M) := by
    simp only [β,l,sub_zero,hθ.2.2]
  have h₁ (θ : Dir) : β θ l = (p:M) := by simp only [β,sub_self,zero_smul,A.origin]
  unfold WallDiff at hx
  have hlast (θ : Dir) (hθ : Hits A.toFlow θ x) :=
    d.last_direction he hg' height8.model (height8.zero_height x)
      (height_bent hc x he hm) hl (hseg θ hθ) (h₀ θ hθ) (h₁ θ) _ hx.hasFDerivWithinAt
  obtain ⟨w,hw,hw',ha,hw₀⟩ := hlast u hu
  obtain ⟨z,hz,hz',hb,hz₀⟩ := hlast v hv
  have heq := inward_unique hm.pos hw hz hw' hz' (fun a h => neg_injective ((ha a h).symm.trans (hb a h)))
  subst z
  have hin : MapsTo (β u) (Ioo 0 l) ((I8).interior M) := by
    intro s hs
    exact (beam_inside (A:=A) (θ:=u) (wall_short hc) hl hu.2.1
      (s:=l-s) ⟨sub_pos.mpr hs.2,sub_lt_self l hs.1⟩).2
  have happ := segment_unique (I:=I8) (hseg u hu) (hseg v hv) hin (hw₀.1.trans hz₀.1.symm)
  apply k.initial_inj hl hu.2.1 hv.2.1
  intro t ht
  have ht' : l-t ∈ Icc 0 l := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  simpa only [β,sub_sub_cancel] using happ ht'

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable {A : Polar (Space 8) p} {x : (I8).boundary M} {u v : Dir}

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem FullPolar.single_ae (k : FullPolar c A) (hc : (height8.boundaryForm M).lower 1) :
    ∀ᵐ y ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)), {θ : Dir | Hits A.toFlow θ y}.Subsingleton := by
  filter_upwards [ae_wallDiff (p:M)] with y hy
  exact fun _ hu _ hv => k.unique_of_diff hc hy hu hv

/-- 固定极点，正则出口的像覆盖七维 Hausdorff 测度下几乎所有边界点。 -/
theorem ExitCoordinates.full (e : ExitCoordinates M)
    (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M) :
    ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)),
      x ∈ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p :=
  e.full_of_unique hc c p ((polarAt_full hc c p).single_ae hc)

end BoundaryArea.Eight
end
end

/-! ## ExitMeasure -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 正则方向上的实际换元公式。沿弦数据只用于后面的逐点比较，满测性来自几何。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ExitCoordinates
variable (e : ExitCoordinates M) (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M)

local notation "D₀" => e.matrixAt hc c

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_hit {θ : Dir} (hu : θ ∈ regularDirs D₀ p) :
    Hits (polarAt hc c p).toFlow θ (landing hc c D₀ p θ) := by
  rw [e.agrees hc c p hu]
  rw [e.directions hc c p] at hu
  exact (interior_subset hu).1

theorem actual_map : MetricVolume.RegularMap (Space 7) (landing hc c D₀ p)
    (fun u => |(D₀ p u).det|) (regularDirs D₀ p) := by
  have ho : IsOpen (regularDirs D₀ p) := by
    rw [e.directions hc c p]
    exact isOpen_interior
  have ht : ContinuousOn (landing hc c D₀ p) (regularDirs D₀ p) :=
    (polarAt_full hc c p).hit_continuous hc (fun _ hu => e.actual_hit hc c p hu)
  have hp : ∀ u ∈ regularDirs D₀ p, 0 < |(D₀ p u).det| := fun _ hu => abs_pos.mpr hu
  have hq := fun u (hu : u ∈ regularDirs D₀ p) => e.exit_chart hc c p hu
  exact ⟨ho,fun _ hu => abs_eq_zero.mpr (not_ne_iff.mp hu),hp,⟨p,fun _ hu => if_neg hu⟩,
    MetricVolume.weight_of_charts ho ht hp hq,ht,e.injective hc c p,hq⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_inward : regularDirs D₀ p ⊆ facing c := by
  intro u hu
  apply (polarAt_full hc c p).facing (D:=D₀ p)
  exact (show p ≠ landing hc c D₀ p u from
    dist_pos.mp (show 0 < dist p (landing hc c D₀ p u) from (e.actual_hit hc c p hu).1)).symm

theorem pushforward :
    surface ((I8).boundary M) =
      Measure.map (landing hc c D₀ p) ((Angle.directions 7 c).withDensity (jacWeight (D₀ p))) :=
  (e.actual_map hc c p).formula (m:=7) (by simp [Space]) (facing_open c).measurableSet
    (e.actual_inward hc c p) (e.full hc c p)

end ExitCoordinates
end BoundaryArea.Eight
end
end

/-! ## SphereOrthogonal -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 从任意接近 1 的两点距离界和开性构造坐标，以球冠投影给出光滑逆。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem orthogonal_local {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {f : X → Y}
    (h : OrthogonalChart f x) (hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)) :
    ∃ P : OpenPartialHomeomorph X Y, x ∈ P.source ∧ ⇑P = f := by
  classical
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨U,hU,hu⟩ := h.2 2 (by norm_num)
  let S := interior U
  let V := interior (f '' S)
  let g := Function.invFunOn f S
  have hs : x ∈ S := mem_interior_iff_mem_nhds.mpr hU
  have hV : V ⊆ f '' S := interior_subset
  have hi : InjOn f S := by
    intro a ha b hb hab
    have e := (hu a (interior_subset ha) b (interior_subset hb)).2
    apply dist_le_zero.mp
    simpa only [id,hab,dist_self,mul_zero] using e
  have hg : ∀ y ∈ V, g y ∈ S ∧ f (g y) = y := by
    intro y hy
    exact ⟨Function.invFunOn_mem (hV hy),Function.invFunOn_eq (hV hy)⟩
  have hf : ContinuousOn f S := by
    apply LipschitzOnWith.continuousOn (K := 2)
    exact LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
      (hu a (interior_subset ha) b (interior_subset hb)).1
  refine ⟨{ toFun := f
            invFun := g
            source := S ∩ f ⁻¹' V
            target := V
            map_source' := fun _ ha => ha.2
            map_target' := fun y hy => ⟨(hg y hy).1,show f (g y) ∈ V by rw [(hg y hy).2]; exact hy⟩
            left_inv' := fun a ha => hi (hg _ ha.2).1 ha.1 (hg _ ha.2).2
            right_inv' := fun y hy => (hg y hy).2
            open_source := hf.isOpen_inter_preimage isOpen_interior isOpen_interior
            open_target := isOpen_interior
            continuousOn_toFun := hf.mono inter_subset_left
            continuousOn_invFun := ?_ },⟨hs,mem_interior_iff_mem_nhds.mpr
             (hop S (isOpen_interior.mem_nhds hs))⟩,rfl⟩
  apply LipschitzOnWith.continuousOn (K := 2)
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have he := (hu _ (interior_subset (hg y hy).1) _ (interior_subset (hg z hz).1)).2
  rwa [(hg y hy).2,(hg z hz).2] at he

end BoundaryArea.Eight
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem cap_orthogonal (x : Dir) : OrthogonalChart (Angle.drop x) x := by
  refine ⟨(drop_lip x).continuous.continuousAt,fun K hk => ?_⟩
  have hk' : 1 < (K:ℝ) := by exact_mod_cast hk
  let r : ℝ := 1 - (K:ℝ)⁻¹
  have hr : 0 < r := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk')
  refine ⟨ball x r,ball_mem_nhds _ hr,?_⟩
  intro y hy z hz
  change dist (Angle.drop x y) (Angle.drop x z) ≤ K * dist y z ∧
    dist y z ≤ K * dist (Angle.drop x y) (Angle.drop x z)
  refine ⟨((drop_lip x).dist_le_mul y z).trans
    (mul_le_mul_of_nonneg_right (by simpa using hk'.le) dist_nonneg),?_⟩
  have h : 2 * inner ℝ ((y:Space 8)-(z:Space 8)) (x:Space 8) =
      (dist z x - dist y x) * (dist z x + dist y x) := by
    rw [inner_sub_left,mul_comm (dist z x - _),← sq_sub_sq]
    linarith only [dot_dist x y,dot_dist x z]
  have hl : |2 * inner ℝ ((y:Space 8)-(z:Space 8)) (x:Space 8)| ≤ dist y z * (2*r) := by
    rw [h,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have h₁ := abs_dist_sub_le z y x
    rw [dist_comm z y] at h₁
    exact mul_le_mul h₁ (show dist z x + dist y x ≤ 2*r by
      linarith only [mem_ball.mp hz,mem_ball.mp hy]) (by positivity) dist_nonneg
  have hw : dist y z ≤ dist (Angle.drop x y) (Angle.drop x z) +
      |inner ℝ ((y:Space 8)-(z:Space 8)) (x:Space 8)| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,drop_dist,sq_abs]
    linarith only [show 0 ≤ 2 * dist (Angle.drop x y) (Angle.drop x z) *
      |inner ℝ ((y:Space 8)-(z:Space 8)) (x:Space 8)| by positivity]
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hl
  dsimp [r] at hl
  apply (inv_mul_le_iff₀ (zero_lt_one.trans hk')).mp
  linarith only [hw,hl]

end BoundaryArea.Eight
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem source_coordinates (x : Dir) :
    ∃ P : OpenPartialHomeomorph Dir (Space 7), x ∈ P.source ∧
      OrthogonalChart P x ∧ ContDiffAt ℝ 1 (fun z => (P.symm z : Space 8)) (P x) := by
  haveI := dim_eight
  let L : Plane x ≃ₗᵢ[ℝ] Space 7 :=
    ((stdOrthonormalBasis ℝ (Plane x)).reindex (finCongr (plane_dim (m:=7) x))).repr
  let f := L ∘ Angle.drop x
  have ho : OrthogonalChart f x := by
    refine ⟨L.continuous.continuousAt.comp (cap_orthogonal x).1,fun K hK => ?_⟩
    obtain ⟨U,hU,hu⟩ := (cap_orthogonal x).2 K hK
    refine ⟨U,hU,fun y hy z hz => ?_⟩
    simpa only [f,Function.comp_apply,L.isometry.dist_eq] using hu y hy z hz
  have hop : ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) := by
    intro U hU
    rw [show f = L ∘ Angle.drop x from rfl,image_comp]
    exact L.toHomeomorph.isOpenMap.image_mem_nhds (drop_open_at x U hU)
  obtain ⟨P,hx,hP⟩ := orthogonal_local ho hop
  refine ⟨P,hx,by rw [hP]; exact ho,?_⟩
  let j : Space 7 →L[ℝ] Space 8 :=
    (Plane x).subtypeL.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r : Space 7 → ℝ := fun z => 1 - inner ℝ z z
  let G : Space 7 → Space 8 := fun z => j z + Real.sqrt (r z) • (x:Space 8)
  have h₀ : P x = 0 := by
    have hd : Angle.drop x x = 0 := by ext; simp [Angle.drop,Angle.self]
    rw [hP,show f x = L (Angle.drop x x) from rfl,hd,map_zero]
  have hr : r (P x) ≠ 0 := by simp [r,h₀]
  have hg : ContDiffAt ℝ 1 G (P x) :=
    j.contDiff.contDiffAt.add (((contDiffAt_const.sub (contDiffAt_id.inner ℝ
      contDiffAt_id)).sqrt hr).smul contDiffAt_const)
  apply hg.congr_of_eventuallyEq
  have hp : ∀ᶠ z in 𝓝 (P x), 0 < inner ℝ (P.symm z : Space 8) (x:Space 8) := by
    have hs : ContinuousAt (fun z => inner ℝ (P.symm z : Space 8) (x:Space 8)) (P x) :=
      (continuous_subtype_val.continuousAt.comp
      (P.continuousAt_symm (P.map_source hx))).inner (continuousAt_const (y:=(x:Space 8)))
    exact hs.eventually (lt_mem_nhds (by dsimp; rw [P.left_inv hx,Angle.self]; norm_num))
  filter_upwards [hp,P.open_target.mem_nhds (P.map_source hx)] with z hz ht
  let y := P.symm z
  have he : z = L (Angle.drop x y) := by
    change z = f y
    rw [← hP]; exact (P.right_inv ht).symm
  have hj : j z = (Angle.drop x y : Space 8) := by
    change (L.symm z : Space 8) = _
    rw [he,L.symm_apply_apply]
  have hq : r z = (inner ℝ (y:Space 8) (x:Space 8))^2 := by
    rw [show r z = 1 - inner ℝ z z from rfl,real_inner_self_eq_norm_sq,he,L.norm_map]
    change 1 - ‖(y:Space 8) - inner ℝ (y:Space 8) (x:Space 8) • (x:Space 8)‖^2 = _
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,Angle.unit,Angle.unit,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  unfold G
  rw [hj,hq,Real.sqrt_sq hz.le]
  exact (sub_add_cancel _ _).symm

end BoundaryArea.Eight
end
end

/-! ## DistanceChart -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 度量连续性与两点距离的局部双侧比较。最短段仅在开区间内求导。 -/
noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem norm_difference {F : Type*} [NormedAddCommGroup F] {g : E → F} {q : E} {S : Set E}
    (hg : ContinuousWithinAt g S q) (C : ℝ) :
    ContinuousWithinAt (fun y => ‖g y - g q‖ * C) S q ∧ ‖g q - g q‖ * C = 0 :=
  ⟨(hg.sub continuousWithinAt_const).norm.mul continuousWithinAt_const,by simp⟩

theorem nearby_quadratic {g : E → Form E} {q : E} {S : Set E}
    (hg : ContinuousWithinAt g S q)
    (L : E ≃L[ℝ] E) (hl : ∀ v, g q (L v) (L v) = ‖v‖^2)
    {K : ℝ} (hk : 1 < K) :
    ∀ᶠ y in 𝓝[S] q, ∀ w, g y w w ≤ (K*‖L.symm w‖)^2 ∧
      ‖L.symm w‖^2 ≤ K^2 * g y w w := by
  let a := fun y => ‖g y - g q‖ * ‖(L : E →L[ℝ] E)‖^2
  have he := norm_difference (E:=E) (F:=Form E) (g:=g) (q:=q) (S:=S) hg (‖(L : E →L[ℝ] E)‖^2)
  have ha : ContinuousWithinAt a S q := he.1
  have h₀ : a q = 0 := he.2
  have h₁ : 1 < K^2 := by nlinarith
  have hu : ∀ᶠ y in 𝓝[S] q, a y + 1 < K^2 :=
    (ha.add continuousWithinAt_const).eventually (gt_mem_nhds (by simpa [h₀] using h₁))
  have hd : ∀ᶠ y in 𝓝[S] q, 1 < K^2 * (1 - a y) :=
    (continuousWithinAt_const.mul (continuousWithinAt_const.sub ha)).eventually
      (lt_mem_nhds (by simpa [h₀] using h₁))
  filter_upwards [hu,hd] with y hy hy' w
  let v := L.symm w
  have hw : ‖w‖ ≤ ‖(L : E →L[ℝ] E)‖ * ‖v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply,v] using
      (L : E →L[ℝ] E).le_opNorm v
  have hb : |g y w w - ‖v‖^2| ≤ a y * ‖v‖^2 := by
    have he : g q w w = ‖v‖^2 := by simpa [v] using hl v
    calc
      _ = ‖(g y - g q) w w‖ := by rw [← he]; simp [Real.norm_eq_abs]
      _ ≤ ‖g y - g q‖ * ‖w‖ * ‖w‖ := (g y - g q).le_opNorm₂ w w
      _ ≤ ‖g y - g q‖ * (‖(L : E →L[ℝ] E)‖ * ‖v‖)^2 := by
        rw [mul_assoc,← sq]
        gcongr
      _ = _ := by rw [mul_pow,← mul_assoc]
  change g y w w ≤ (K*‖v‖)^2 ∧ ‖v‖^2 ≤ K^2 * g y w w
  rw [mul_pow]
  constructor
  · linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_right hy.le (sq_nonneg ‖v‖)]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sq_nonneg K),
      mul_le_mul_of_nonneg_right hy'.le (sq_nonneg ‖v‖)]

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem open_speed {z : ℝ → E} {l K : ℝ} (hl : 0 < l)
    (hc : ContinuousOn z (Icc 0 l))
    (hd : ∀ t ∈ Ioo 0 l, DifferentiableAt ℝ z t ∧ ‖deriv z t‖ ≤ K) :
    dist (z 0) (z l) ≤ K*l := by
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
    (hc 0 (left_mem_Icc.mpr hl.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hl))
  have hu : Tendsto (fun t => z (l-t)) (𝓝[>] 0) (𝓝 (z l)) := by
    apply (hc l (right_mem_Icc.mpr hl.le)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x:=l)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT hl] with t h
      exact ⟨sub_nonneg.mpr h.2.le,sub_le_self l h.1.le⟩
  have hr : Tendsto (fun t => K * ‖t - (l-t)‖) (𝓝[>] 0) (𝓝 (K*l)) := by
    have hh : Continuous (fun t => K * ‖t - (l-t)‖) := by fun_prop
    simpa [Real.norm_eq_abs,abs_of_pos hl] using
      (hh.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  refine le_of_tendsto_of_tendsto (ht.dist hu) hr ?_
  filter_upwards [Ioo_mem_nhdsGT hl] with t h
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (hd s hs).1)
    (fun s hs => (hd s hs).2) (convex_Ioo 0 l)
    ⟨sub_pos.mpr h.2,sub_lt_self l h.1⟩ h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

theorem upper_straight {A : Set E} (hA : Convex ℝ A) (ht : A ⊆ (extChartAt I p).target)
    {a b : M} (ha : a ∈ (extChartAt I p).source) (hb : b ∈ (extChartAt I p).source)
    (h₀ : extChartAt I p a ∈ A) (h₁ : extChartAt I p b ∈ A)
    (T : E →L[ℝ] E) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ y ∈ A, ∀ w, metricIn I p y w w ≤ (K * ‖T w‖)^2) :
    dist a b ≤ K * dist (T (extChartAt I p a)) (T (extChartAt I p b)) := by
  let φ := extChartAt I p
  let z := fun s : ℝ => s • (φ b - φ a) + φ a
  have hz (s) (hs : s ∈ Icc 0 1) : z s ∈ A := by
    rw [show z s = AffineMap.lineMap (φ a) (φ b) s from (AffineMap.lineMap_apply_module' _ _ _).symm]
    exact hA.lineMap_mem h₀ h₁ hs
  have h₅ : MapsTo z (Icc 0 1) φ.target := fun s h => ht (hz s h)
  have h₆ : ContDiffOn ℝ 1 z (Icc 0 1) :=
    ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
  have h₈ : ∀ s ∈ Ioo (0:ℝ) 1, metricIn I p (z s) (deriv z s) (deriv z s) ≤
      (K * ‖T (φ b - φ a)‖)^2 := by
    intro s hs
    have hd : HasDerivAt z (φ b - φ a) s := by
      simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (φ b - φ a)).add_const (φ a))
    rw [hd.deriv]
    exact hu _ (hz s (Ioo_subset_Icc_self hs)) _
  have he := travel_bound (mul_nonneg hk (norm_nonneg _)) h₆ h₅ h₈
  rw [dist_comm (T _),dist_eq_norm (T _)]
  simpa only [z,zero_smul,zero_add,one_smul,sub_add_cancel,φ, (extChartAt I p).left_inv ha,
    (extChartAt I p).left_inv hb,map_sub] using he

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

variable [FiniteDimensional ℝ E] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem lower_segment (hs : ShortCharts (I.interior M))
    (T : E →L[ℝ] E) {K : ℝ} (hk : 0 ≤ K) {A : Set E}
    (hd : ∀ y ∈ A, ∀ w, ‖T w‖^2 ≤ K^2 * metricIn I p y w w)
    {r : ℝ} (hA : ∀ a ∈ ball p (3*r), a ∈ (extChartAt I p).source ∧ extChartAt I p a ∈ A)
    {a b : M} (ha : a ∈ ball p r) (hb : b ∈ ball p r) :
    dist (T (extChartAt I p a)) (T (extChartAt I p b)) ≤ K * dist a b := by
  by_cases hn : a = b
  · simp [hn]
  let φ := extChartAt I p
  let l := dist a b
  obtain ⟨γ,h₀,h₁,hγ,hi⟩ := unit_segment hs hn
  have hm (t) (ht : t ∈ Icc 0 l) : γ t ∈ φ.source ∧ φ (γ t) ∈ A := by
    apply hA
    have he : dist (γ t) a = t := by
      conv_lhs => rhs; rw [← h₀]
      rw [hγ t ht 0 (left_mem_Icc.mpr dist_nonneg),sub_zero,abs_of_nonneg ht.1]
    rw [mem_ball]
    have h₃ := dist_triangle (γ t) a p
    have h₄ := dist_triangle a p b
    rw [dist_comm p b] at h₄
    linarith only [mem_ball.mp ha,mem_ball.mp hb,he,h₃,h₄,show t ≤ dist a b from ht.2]
  let z := T ∘ φ ∘ γ
  have hc : ContinuousOn z (Icc 0 l) := T.continuous.comp_continuousOn
    ((continuousOn_extChartAt (I:=I) p).comp hγ.cont (fun t ht => (hm t ht).1))
  have hv (t) (ht : t ∈ Ioo 0 l) : DifferentiableAt ℝ z t ∧ ‖deriv z t‖ ≤ K := by
    obtain ⟨_,hg,hn',_⟩ := segment_geodesic hγ ht hi
    obtain ⟨hp,hq⟩ := hm t (Ioo_subset_Icc_self ht)
    have hφ := mdifferentiableAt_extChartAt (I:=I) (x:=p)
      (show γ t ∈ (chartAt H p).source by rwa [← extChartAt_source I])
    have hd' : DifferentiableAt ℝ (φ ∘ γ) t :=
      mdifferentiableAt_iff_differentiableAt.mp (hφ.comp t hg)
    have hT := T.hasFDerivAt.comp_hasDerivAt t hd'.hasDerivAt
    refine ⟨hT.differentiableAt,le_of_sq_le_sq ?_ hk⟩
    rw [show deriv z t = _ from hT.deriv]
    have h := hd _ hq (deriv (φ ∘ γ) t)
    have he := chart_velocity hg hp
    dsimp only [Function.comp_apply] at he
    rw [he,hn',mul_one] at h
    exact h
  have h := open_speed (dist_pos.mpr hn) hc hv
  simpa only [z,Function.comp_apply,h₀,h₁] using h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)] {p x : M}
    [IsRiemannianManifold I M] {g : E → Form E}

variable [FiniteDimensional ℝ E] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 3 E (fun x : M => TangentSpace I x)]

theorem chart_between (hs : ShortCharts (I.interior M)) (p : M)
    (L : E ≃L[ℝ] E)
    (hl : ∀ v, metricIn I p (extChartAt I p p) (L v) (L v) = ‖v‖^2)
    {K : ℝ} (hk : 1 < K) :
    ∃ U ∈ 𝓝 p, U ⊆ (extChartAt I p).source ∧
      ∀ a ∈ U, ∀ b ∈ U,
        dist (L.symm (extChartAt I p a)) (L.symm (extChartAt I p b)) ≤ K*dist a b ∧
        dist a b ≤ K*dist (L.symm (extChartAt I p a)) (L.symm (extChartAt I p b)) := by
  haveI : IsManifold I 1 M := IsManifold.of_le (n:=3) (by norm_num)
  let φ := extChartAt I p
  have hq := nearby_quadratic (g:=metricIn I p) (metricIn_order (k:=3) I p).continuousWithinAt L hl hk
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I:=I) p) hq)
  let A := ball (φ p) ε ∩ range I
  have hA : Convex ℝ A := (convex_ball _ _).inter I.convex_range
  have hn : ∀ᶠ a in 𝓝 p, a ∈ φ.source ∧ φ a ∈ A := by
    filter_upwards [extChartAt_source_mem_nhds (I:=I) p,
      (continuousAt_extChartAt (I:=I) p).preimage_mem_nhds (ball_mem_nhds _ hε)] with a ha hb
    exact ⟨ha,hb,extChartAt_target_subset_range p (φ.map_source ha)⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let r := δ/3
  have h₁ (a) (ha : a ∈ ball p (3*r)) : a ∈ φ.source ∧ φ a ∈ A :=
    h _ (ball_subset_ball (by unfold r; linarith) ha)
  have h₂ (a) (ha : a ∈ ball p r) : a ∈ φ.source ∧ φ a ∈ A :=
    h _ (ball_subset_ball (by unfold r; linarith) ha)
  have h₃ : 0 ≤ K := zero_le_one.trans hk.le
  refine ⟨ball p r,ball_mem_nhds p (by unfold r; positivity),fun a ha => (h₂ a ha).1,?_⟩
  intro a ha b hb
  exact ⟨lower_segment hs L.symm.toContinuousLinearMap h₃
      (fun _ hy w => ((he hy).2 w).2) h₁ ha hb,
    upper_straight hA (fun _ hy => (he hy).1) (h₂ a ha).1 (h₂ b hb).1 (h₂ a ha).2 (h₂ b hb).2
      L.symm.toContinuousLinearMap h₃ (fun _ hy w => ((he hy).2 w).1)⟩

end BoundaryArea.LC
end
end

/-! ## NaturalCoordinates -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 由度量下的正交标架和半空间模型构造实际的边界正交坐标。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]

variable {p : (I8).boundary M} {c : Dir}

theorem target_plane (p : (I8).boundary M) (c : Dir) :
    ∃ (L : Space 8 ≃L[ℝ] Space 8) (T : Space 8 →L[ℝ] Space 7) (B : Space 7 →L[ℝ] Space 8),
      (∀ v, metricIn I8 (p:M) (extChartAt I8 (p:M) (p:M)) (L v) (L v) = ‖v‖^2) ∧
      (∀ z, height8.h (B z) = 0 ∧ T (B z) = z) ∧
      ∀ w, height8.h w = 0 → B (T w) = w ∧ ‖T w‖ = ‖L.symm w‖ := by
  haveI := dim_eight
  obtain ⟨L,hL,_,he⟩ := pole_axis (p:=p) (G:=metricIn I8 (p:M)) (fun _ _ => rfl) c
  let R : Plane c ≃ₗᵢ[ℝ] Space 7 :=
    ((stdOrthonormalBasis ℝ (Plane c)).reindex (finCongr (plane_dim (m:=7) c))).repr
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Plane c).orthogonalProjection.comp L.symm.toContinuousLinearMap)
  let B := L.toContinuousLinearMap.comp
    ((Plane c).subtypeL.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have h₀ : ‖height8.raw (p:M)‖⁻¹ ≠ 0 := by
    intro hh
    have h := he c
    rw [Angle.self,hh,zero_mul] at h
    exact one_ne_zero h
  refine ⟨L,T,B,fun v => (hL v v).trans (real_inner_self_eq_norm_sq v),?_,?_⟩
  · intro z
    let v := R.symm z
    have hv : inner ℝ (v:Space 8) (c:Space 8) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
    constructor
    · rw [he] at hv
      exact (mul_eq_zero.mp hv).resolve_left h₀
    · change R ((Plane c).orthogonalProjection (L.symm (L (v:Space 8)))) = z
      rw [L.symm_apply_apply,Submodule.orthogonalProjection_mem_subspace_eq_self]
      exact R.apply_symm_apply z
  · intro w hw
    have hm : L.symm w ∈ Plane c := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [he,L.apply_symm_apply,hw,mul_zero]
    let v : Plane c := ⟨L.symm w,hm⟩
    have ht : T w = R v := by
      change R ((Plane c).orthogonalProjection (v:Space 8)) = _
      rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    rw [ht,R.norm_map]
    refine ⟨?_,rfl⟩
    change L (R.symm (R v) : Space 8) = w
    rw [R.symm_apply_apply]
    exact L.apply_symm_apply w

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 1 M]

theorem target_open (p : (I8).boundary M)
    (T : Space 8 →L[ℝ] Space 7) (B : Space 7 →L[ℝ] Space 8)
    (hb : ∀ z, height8.h (B z) = 0 ∧ T (B z) = z)
    (ht : ∀ w, height8.h w = 0 → B (T w) = w)
    (U : Set ((I8).boundary M)) (hu : U ∈ 𝓝 p) :
    (fun y : (I8).boundary M => T (extChartAt I8 (p:M) (y:M))) '' U ∈
      𝓝 (T (extChartAt I8 (p:M) (p:M))) := by
  let φ := extChartAt I8 (p:M)
  let q := T (φ (p:M))
  have he : B q = φ (p:M) := ht _ (height8.zero_height p)
  have hl : Tendsto B (𝓝 q) (𝓝 (φ (p:M))) := by
    rw [← he]; exact B.continuous.continuousAt
  have hr : Tendsto B (𝓝 q) (𝓝[range I8] (φ (p:M))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hl,Eventually.of_forall fun z => ?_⟩
    rw [height8.model]
    exact (hb z).1.ge
  obtain ⟨r,hr',hU⟩ := Metric.mem_nhds_iff.mp hu
  have hd : Tendsto (fun z => φ.symm (B z)) (𝓝 q) (𝓝 (p:M)) := by
    have h := (continuousAt_extChartAt_symm (I:=I8) (p:M)).tendsto.comp hl
    rwa [(extChartAt I8 (p:M)).left_inv (mem_extChartAt_source _)] at h
  filter_upwards [hr (extChartAt_target_mem_nhdsWithin (I:=I8) (p:M)),
      hd (ball_mem_nhds _ hr')] with z hz hdist
  have hq : φ (φ.symm (B z)) = B z := φ.right_inv hz
  have hy : φ.symm (B z) ∈ (I8).boundary M := by
    apply (wall_chart (φ.map_target hz)).mpr
    change height8.h (φ (φ.symm (B z))) = 0
    rw [hq]; exact (hb z).1
  refine ⟨⟨_,hy⟩,hU hdist,?_⟩
  change T (φ (φ.symm (B z))) = z
  rw [hq]; exact (hb z).2

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]

theorem target_coordinates (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M) :
    ∃ P : OpenPartialHomeomorph ((I8).boundary M) (Space 7), p ∈ P.source ∧
      MetricVolume.OrthogonalChart P p ∧
      ∃ T : Space 8 →L[ℝ] Space 7, ∀ᶠ y in 𝓝 p, P y = T (extChartAt I8 (p:M) (y:M)) := by
  haveI : IsManifold I8 1 M := IsManifold.of_le (n:=3) (by norm_num)
  obtain ⟨L,T,B,hL,hB,hT⟩ := target_plane p c
  let φ := extChartAt I8 (p:M)
  let f := fun y : (I8).boundary M => T (φ (y:M))
  have hf : MetricVolume.OrthogonalChart f p := by
    have hh : ContinuousAt (fun y : (I8).boundary M => φ (y:M)) p :=
      (continuousAt_extChartAt (I:=I8) (p:M)).comp continuous_subtype_val.continuousAt
    refine ⟨T.continuous.continuousAt.comp hh,?_⟩
    intro K hK
    have hk : 1 < (K:ℝ) := by exact_mod_cast hK
    obtain ⟨U,hU,hs,h⟩ := chart_between (wall_short hc) (p:M) L hL hk
    refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,?_⟩
    intro a ha b hb
    have ha' : height8.h (φ (a:M)) = 0 := (wall_chart (hs ha)).mp a.property
    have hb' : height8.h (φ (b:M)) = 0 := (wall_chart (hs hb)).mp b.property
    have he : dist (f a) (f b) = dist (L.symm (φ (a:M))) (L.symm (φ (b:M))) := by
      unfold f
      rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
      exact (hT _ (by rw [map_sub,ha',hb',sub_zero])).2
    rw [he]
    exact h _ ha _ hb
  obtain ⟨P,hp,he⟩ := orthogonal_local hf (target_open p T B hB (fun _ hv => (hT _ hv).1))
  exact ⟨P,hp,by rw [he]; exact hf,T,Eventually.of_forall fun y => congrFun he y⟩

def naturalCoordinates (hc : (height8.boundaryForm M).lower 1) (c : Dir) : ExitCoordinates M where
  src u := (source_coordinates u).choose
  dst x := (target_coordinates hc c x).choose
  src_mem u := (source_coordinates u).choose_spec.1
  dst_mem x := (target_coordinates hc c x).choose_spec.1
  source_orth u := (source_coordinates u).choose_spec.2.1
  target_orth x := (target_coordinates hc c x).choose_spec.2.1
  smooth u := (source_coordinates u).choose_spec.2.2
  project x := (target_coordinates hc c x).choose_spec.2.2

end BoundaryArea.Eight
end
end

/-! ## RegularImage -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 固定极点的正则出口像满测和真实出口换元。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M]

def exitMatrix (hc : (height8.boundaryForm M).lower 1) (c : Dir) :=
  (naturalCoordinates hc c).matrixAt hc c

def regularImage (hc : (height8.boundaryForm M).lower 1) (c : Dir) (p : (I8).boundary M) :=
  landing hc c (exitMatrix hc c) p '' regularDirs (exitMatrix hc c) p

/-- 原空间取标准 Borel 结构，结论直接作用在边界点集上。 -/
theorem regular_complement_null (hc : (height8.boundaryForm M).lower 1)
    (c : Dir) (p : (I8).boundary M) :
    letI := borel M
    letI : BorelSpace M := ⟨rfl⟩
    μH[(7:ℝ)] (((I8).boundary M) \ (Subtype.val '' regularImage hc c p)) = 0 := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have h : ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)), x ∈ regularImage hc c p :=
    (naturalCoordinates hc c).full hc c p
  have hn : μH[(7:ℝ)] ((regularImage hc c p)ᶜ) = 0 := by
    simpa only [ae_iff,Set.compl_setOf] using h
  have hh := (isometry_subtype_coe (s:=(I8).boundary M)).hausdorffMeasure_image
    (Or.inl (show (0:ℝ) ≤ 7 by norm_num)) ((regularImage hc c p)ᶜ)
  rw [hn] at hh
  refine measure_mono_null ?_ hh
  intro x hx
  exact ⟨⟨x,hx.1⟩,fun h => hx.2 ⟨_,h,rfl⟩,rfl⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem regular_full8 (hc : (height8.boundaryForm M).lower 1)
    (c : Dir) (p : (I8).boundary M) :
    ∀ᵐ x ∂(μH[(7:ℝ)] : Measure ((I8).boundary M)), x ∈ regularImage hc c p :=
  (naturalCoordinates hc c).full hc c p

theorem exit_formula8 (hc : (height8.boundaryForm M).lower 1)
    (c : Dir) (p : (I8).boundary M) :
    surface ((I8).boundary M) =
      Measure.map (landing hc c (exitMatrix hc c) p)
        ((Angle.directions 7 c).withDensity (jacWeight (exitMatrix hc c p))) :=
  (naturalCoordinates hc c).pushforward hc c p
end BoundaryArea.Eight
end
end

/-! ## InverseExit -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 正则出口在两个开集之间是同胚。像稠密且满测，逆映射给出唯一初方向。 -/
noncomputable section
open MeasureTheory Metric Set Module Filter Topology Submodule
open scoped ENNReal NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem surface_pos {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {m : ℕ}
    (he : finrank ℝ Y = m) {U : Set Y} {x : Y} (hu : U ∈ 𝓝 x) :
    0 < μH[(m:ℝ)] U := by
  haveI : (μH[(m:ℝ)] : Measure Y).IsAddHaarMeasure := by rw [← he]; infer_instance
  exact lt_of_lt_of_le (isOpen_interior.measure_pos _ ⟨x,mem_interior_iff_mem_nhds.mpr hu⟩)
    (measure_mono interior_subset)

theorem dense_via_charts {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : S → OpenPartialHomeomorph S (Space 7)) (hp : ∀ x, x ∈ (P x).source)
    (ho : ∀ x, OrthogonalChart (P x) x) {V : Set S}
    (h : ∀ᵐ x ∂surface S, x ∈ V) : Dense V := by
  intro x
  by_contra hx
  obtain ⟨U,hU,hu⟩ := (ho x).2 2 (by norm_num)
  let W := U ∩ (closure V)ᶜ
  have hm : W ∈ 𝓝 x := inter_mem hU (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hw : surface S W = 0 := measure_mono_null
    (show W ⊆ {x | x ∉ V} from fun _ hw hv => hw.2 (subset_closure hv)) (ae_iff.mp h)
  have he : ∀ a ∈ W, ∀ b ∈ W, dist (P x a) (P x b) ≤ (↑(2:ℝ≥0):ℝ) * dist (id a) (id b) :=
    fun a ha b hb => (hu a ha.1 b hb.1).1
  have hg := MetricVolume.compare (m:=7) he
  rw [image_id,show μH[((7:ℕ):ℝ)] W = 0 from hw,mul_zero] at hg
  exact (surface_pos (show finrank ℝ (Space 7) = 7 by simp [Space]) ((P x).image_mem_nhds (hp x) hm)).not_ge hg

end BoundaryArea.Eight
end

noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem regular_homeomorphism {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nonempty X]
    {f : X → Y} {w : X → ℝ} {R : Set X} (h : RegularMap E f w R) (hi : InjOn f R) :
    ∃ P : OpenPartialHomeomorph X Y, P.source = R ∧ P.target = f '' R ∧ ⇑P = f := by
  let e := InjOn.toPartialEquiv f R hi
  have hop : IsOpenMap (R.restrict f) := by
    intro U hU
    have hv : IsOpen ((Subtype.val : R → X) '' U) :=
      h.op.isOpenMap_subtype_val U hU
    have hs : (Subtype.val : R → X) '' U ⊆ R := by
      rintro _ ⟨a,_,rfl⟩
      exact a.property
    rw [show R.restrict f = f ∘ (Subtype.val : R → X) from rfl,image_comp]
    exact h.open_image hv hs
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e h.cf hop h.op,rfl,rfl,rfl⟩

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M)

theorem exit_homeomorphism :
    ∃ P : OpenPartialHomeomorph Dir ((I8).boundary M),
      P.source = regularDirs (exitMatrix hc c) p ∧ P.target = regularImage hc c p ∧
      ⇑P = landing hc c (exitMatrix hc c) p := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  haveI : Nonempty Dir := ⟨c⟩
  exact regular_homeomorphism ((naturalCoordinates hc c).actual_map hc c p)
    ((naturalCoordinates hc c).injective hc c p)

theorem open_dense_regular : IsOpen (regularImage hc c p) ∧ Dense (regularImage hc c p) := by
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  let e := naturalCoordinates hc c
  obtain ⟨P,_,ht,_⟩ := exit_homeomorphism hc c p
  exact ⟨ht ▸ P.open_target,dense_via_charts e.dst e.dst_mem e.target_orth (regular_full8 hc c p)⟩

def firstDirection := (exit_homeomorphism hc c p).choose.symm

theorem first_direction_spec {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    firstDirection hc c p x ∈ regularDirs (exitMatrix hc c) p ∧
      ∀ u, Hits (polarAt hc c p).toFlow u x ↔ u = firstDirection hc c p x := by
  let P := (exit_homeomorphism hc c p).choose
  let e := naturalCoordinates hc c
  obtain ⟨hs,ht,hf⟩ := (exit_homeomorphism hc c p).choose_spec
  have hx' : x ∈ P.target := by rwa [show P.target = _ from ht]
  have hu : P.symm x ∈ regularDirs (e.matrixAt hc c) p := hs ▸ P.map_target hx'
  have he : landing hc c (e.matrixAt hc c) p (P.symm x) = x :=
    (congrFun hf (P.symm x)).symm.trans (P.right_inv hx')
  have h := e.actual_hit hc c p hu
  rw [he] at h
  rw [e.agrees hc c p hu] at he
  refine ⟨hu,fun u => ⟨fun ha => ?_,fun hb => hb.symm ▸ h⟩⟩
  rw [e.directions hc c p] at hu
  exact (interior_subset hu).2.1 u (he.symm ▸ ha)

theorem first_direction_continuous {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    ContinuousAt (firstDirection hc c p) x :=
  (exit_homeomorphism hc c p).choose.continuousAt_symm
    (by rwa [(exit_homeomorphism hc c p).choose_spec.2.1])

end BoundaryArea.Eight
end
end

/-! ## RegularDistance -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
/-! 将出口微分通过逆函数定理转回终点。在正则像上得到弦长与初方向的局部一阶正则性和切向导数的严格界。 -/
noncomputable section
open Metric Set Module Filter Topology Submodule
open scoped NNReal RealInnerProductSpace
namespace BoundaryArea.Eight
open Intrinsic Angle MetricVolume

theorem transfer_regular {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : OpenPartialHomeomorph X (Space 7)} {Q : OpenPartialHomeomorph Y (Space 7)}
    {u : X} (hp : u ∈ P.source) {X₀ : X → Y} (hq : X₀ u ∈ Q.source)
    (hx : ContinuousAt X₀ u)
    {w : Y → F} {f : Space 7 → Space 7} (he : f = Q ∘ X₀ ∘ P.symm)
    (hc : ContDiffAt ℝ 1 f (P u)) (hn : (fderiv ℝ f (P u)).det ≠ 0)
    (hw : ContDiffAt ℝ 1 (w ∘ X₀ ∘ P.symm) (P u)) :
    ContDiffAt ℝ 1 (w ∘ Q.symm) (Q (X₀ u)) := by
  let L := fderiv ℝ f (P u)
  let A := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have hd : HasFDerivAt f (A : Space 7 →L[ℝ] Space 7) (P u) :=
    (hc.differentiableAt le_rfl).hasFDerivAt
  let T := ContDiffAt.toOpenPartialHomeomorph f hc hd le_rfl
  have ht : P u ∈ T.source := hc.mem_toOpenPartialHomeomorph_source hd le_rfl
  have hf : T (P u) = Q (X₀ u) := by
    change f (P u) = _
    rw [he,Function.comp_apply,Function.comp_apply,P.left_inv hp]
  have hb : ContDiffAt ℝ 1 (⇑T.symm) (T (P u)) :=
    T.contDiffAt_symm (T.map_source ht) (f₀':=A)
      (by rw [T.left_inv ht]; exact hd) (by rw [T.left_inv ht]; exact hc)
  rw [← hf]
  have h₁ : ContDiffAt ℝ 1 ((w ∘ X₀ ∘ P.symm) ∘ T.symm) (T (P u)) :=
    ContDiffAt.comp _ (by rw [T.left_inv ht]; exact hw) hb
  apply h₁.congr_of_eventuallyEq
  have h₂ : Tendsto T.symm (𝓝 (T (P u))) (𝓝 (P u)) := by
    have h := hb.continuousAt.tendsto
    rwa [T.left_inv ht] at h
  have h₃ : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have h := (P.continuousAt_symm (P.map_source hp)).tendsto
    rwa [P.left_inv hp] at h
  have h₄ := hx.tendsto.comp (h₃.comp h₂)
  filter_upwards [T.open_target.mem_nhds (T.map_source ht),
    h₄ (Q.open_source.mem_nhds hq)] with a ha hu
  have h : Q (X₀ (P.symm (T.symm a))) = a := by
    have hg : f (T.symm a) = a := T.right_inv ha
    rw [he] at hg
    exact hg
  exact congrArg w ((congrArg Q.symm h.symm).trans (Q.left_inv hu))

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M)

open ExitCoordinates

def arrivalData (x : (I8).boundary M) : ℝ × Space 8 :=
  (dist p x,(firstDirection hc c p x : Space 8))

theorem regular_arrival {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    let Q := (naturalCoordinates hc c).dst x
    ContDiffAt ℝ 1 (arrivalData hc c p ∘ Q.symm) (Q x) := by
  let e := naturalCoordinates hc c
  let X := endpoint hc c p
  obtain ⟨u,hu,rfl⟩ := hx
  rw [show landing hc c (exitMatrix hc c) p u = X u from e.agrees hc c p hu]
  let P := e.src u
  let Q := e.dst (X u)
  let R := regularDirs (e.matrixAt hc c) p
  have hU : u ∈ R := hu
  have hR : IsOpen R := by
    unfold R
    rw [e.directions hc c p]; exact isOpen_interior
  have hE : ∀ v ∈ R, Hits (polarAt hc c p).toFlow v (X v) := by
    intro v hv
    have h := e.actual_hit hc c p hv
    rwa [e.agrees hc c p hv] at h
  have hN := hR.mem_nhds hU
  have hX : ContinuousAt X u :=
    ((polarAt_full hc c p).hit_continuous hc hE).continuousAt hN
  have h₀ : u ∈ interior (hitSet hc c p) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset hN hE)
  have hdet : (e.linear hc c p u).det ≠ 0 := by
    rw [show R = _ from e.directions hc c p] at hU
    exact (interior_subset hU).2.2
  apply transfer_regular (P:=P) (Q:=Q) (X₀:=X) (e.src_mem u) (e.dst_mem _) hX
    (f:=e.expr hc c p u) rfl (e.expr_smooth hc c p h₀) hdet
  obtain ⟨_,τ,_,_,_,_,_,ht,_,_,_,he⟩ :=
    (polarAt_full hc c p).exit_differential hc hE hU
  let W := fun a => (P.symm a : Space 8)
  have hP : P.symm (P u) = u := P.left_inv (e.src_mem u)
  have hw : W (P u) = (u:Space 8) := congrArg Subtype.val hP
  have hτ : ContDiffAt ℝ 1 τ (W (P u)) := hw.symm ▸ ht
  have h₁ : ContDiffAt ℝ 1 (fun a => (τ (W a),W a)) (P u) :=
    (hτ.comp _ (e.smooth u)).prodMk (e.smooth u)
  apply h₁.congr_of_eventuallyEq
  have h₂ : Tendsto P.symm (𝓝 (P u)) (𝓝 u) := by
    have ht' := (P.continuousAt_symm (P.map_source (e.src_mem u))).tendsto
    rwa [hP] at ht'
  rw [nhdsWithin_eq_nhds.mpr hN] at he
  filter_upwards [h₂.eventually he,h₂ hN] with a ha hv
  have hmem : X (P.symm a) ∈ regularImage hc c p := ⟨_,hv,e.agrees hc c p hv⟩
  have hdir := ((first_direction_spec hc c p hmem).2 _).mp (hE _ hv)
  exact Prod.ext ha.1.symm (congrArg Subtype.val hdir.symm)

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M)

theorem regular_distance {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    ContDiffAt ℝ 1 (fun z => dist (p:M) ((extChartAt I8 (x:M)).symm (wall z)))
      (projectWall (extChartAt I8 (x:M) (x:M))) := by
  haveI : IsManifold I8 1 M := IsManifold.of_le (n:=3) (by norm_num)
  haveI : IsContMDiffRiemannianBundle I8 2 (Space 8) (fun y : M => TangentSpace I8 y) :=
    IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
  let φ := extChartAt I8 (x:M)
  let a := projectWall (φ (x:M))
  let e := naturalCoordinates hc c
  let Q := e.dst x
  have hq : x ∈ Q.source := e.dst_mem x
  obtain ⟨T,hT⟩ := e.project x
  have h₀ : wall a = φ (x:M) := wall_project ((wall_chart (mem_extChartAt_source (x:M))).mp x.property)
  have h₁ : T (wall a) = Q x := by rw [h₀]; exact hT.self_of_nhds.symm
  have h₂ : ContDiffAt ℝ 1 (arrivalData hc c p ∘ Q.symm) ((T ∘ wall) a) := by
    rw [Function.comp_apply,h₁]
    exact regular_arrival hc c p hx
  have h₃ := (h₂.comp a (T.contDiff.contDiffAt.comp _ wall.contDiff.contDiffAt)).fst
  apply h₃.congr_of_eventuallyEq
  obtain ⟨U,j,K,hj,ho,hU,hw⟩ := differentiable_patch x
  obtain ⟨b,hb,hbx⟩ := mem_of_mem_nhds hU
  have hba : b = a := by
    have he := (hw b hb).2.2
    rw [hbx] at he
    change b = projectWall (extChartAt I8 (x:M) (x:M))
    rw [he]
    rfl
  subst b
  have hl : Tendsto j (𝓝 a) (𝓝 x) := by
    have ht := (hj.continuousOn.continuousAt (ho.mem_nhds hb)).tendsto
    rwa [hbx] at ht
  filter_upwards [ho.mem_nhds hb,hl.eventually hT,hl (Q.open_source.mem_nhds hq)] with z hz ht hs
  have he : Q.symm (T (wall z)) = j z := by
    rw [← (hw z hz).2.2,← ht]; exact Q.left_inv hs
  change dist (p:M) (φ.symm (wall z)) = dist (p:M) (Q.symm (T (wall z)):M)
  rw [he,(hw z hz).1]

theorem regular_wall_diff {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    WallDiff (p:M) x :=
  wallDiff_of_chart (q:=x) (mem_extChartAt_source (x:M))
    ((regular_distance hc c p hx).differentiableAt le_rfl)

end BoundaryArea.Eight
end

noncomputable section
set_option maxHeartbeats 1120000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.LC
open Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tangential_strict {G : Form E} (hg : Positive G)
    {h : E →L[ℝ] ℝ} {w a : E} (hw : G w w = 1) (hi : 0 < h w)
    (ht : h a = 0) (ha : a ≠ 0) : (-G w a)^2 < G a a := by
  have hn : a - G w a • w ≠ 0 := by
    intro he
    have e := congrArg h (sub_eq_zero.mp he)
    rw [map_smul,smul_eq_mul,ht] at e
    have hz := (mul_eq_zero.mp e.symm).resolve_right hi.ne'
    rw [hz,zero_smul,sub_zero] at he
    exact ha he
  have hp := hg.pos _ hn
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hw,hg.symm a w] at hp
  linarith only [hp]

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]

    [IsRiemannianManifold I8 M]

variable {p : (I8).boundary M} {c : Dir}

variable [CompactSpace M] (hc : (height8.boundaryForm M).lower 1) (c : Dir)
    (p : (I8).boundary M)

theorem regular_gradient {x : (I8).boundary M} (hx : x ∈ regularImage hc c p) :
    let φ := extChartAt I8 (x:M)
    let G := metricIn I8 (x:M) (φ (x:M))
    let S := {a | height8.h a = 0}
    ∃ (A : Space 8 →L[ℝ] ℝ) (w : Space 8),
      HasFDerivWithinAt (fun z => dist (p:M) (φ.symm z)) A S (φ (x:M)) ∧
      G w w = 1 ∧ 0 < height8.h w ∧ (∀ a ∈ S, A a = -G w a) ∧
      ∀ a ∈ S, a ≠ 0 → (A a)^2 < G a a := by
  let A := polarAt hc c p
  let u := firstDirection hc c p x
  have hu : Hits A.toFlow u x := ((first_direction_spec hc c p hx).2 u).mpr rfl
  have hd := regular_wall_diff hc c p hx
  haveI : IsContMDiffRiemannianBundle I8 (↑(3:ℕ)) (Space 8)
      (fun y : M => TangentSpace I8 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (extChartAt I8 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  let l := dist (p:M) (x:M)
  let β := fun (θ : Dir) (s : ℝ) => A.F ((l-s) • (θ:Space 8))
  have hl : 0 < l := hu.1
  have hseg (θ : Dir) (hθ : Hits A.toFlow θ x) : UnitSegment (β θ) l :=
    hθ.unit.backwards le_rfl le_rfl
  have h₀ (θ : Dir) (hθ : Hits A.toFlow θ x) : β θ 0 = (x:M) := by
    simp only [β,l,sub_zero,hθ.2.2]
  have h₁ (θ : Dir) : β θ l = (p:M) := by simp only [β,sub_self,zero_smul,A.origin]
  unfold WallDiff at hd
  have hlast (θ : Dir) (hθ : Hits A.toFlow θ x) :=
    d.last_direction he hg' height8.model (height8.zero_height x)
      (height_bent hc x he hm) hl (hseg θ hθ) (h₀ θ hθ) (h₁ θ) _ hd.hasFDerivWithinAt
  obtain ⟨w,hw,hw',ha,_⟩ := hlast u hu
  have he' := he (show extChartAt I8 (x:M) (x:M) ∈ range I8 from mem_range_self _)
  refine ⟨_,w,hd.hasFDerivWithinAt,he' ▸ hw,hw',?_,?_⟩
  · intro a ht
    rw [ha a ht,he']
  · intro a ht hn
    rw [ha a ht,← he']
    exact tangential_strict hm.pos hw hw' ht hn

end BoundaryArea.Eight
end
end
