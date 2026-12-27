import BoundaryArea.TerminalMetric

/-! 由边界距离的 Rademacher 定理和测地线唯一性得到多值零测，再合并单值临界值的零测性。 -/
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

variable {p : M} {x q : (I4).boundary M}

local instance distWallOne : IsManifold I4 1 M := IsManifold.of_le (n:=3) (by norm_num)

local instance distWallTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

def WallDiff (p : M) (x : (I4).boundary M) : Prop :=
  DifferentiableWithinAt ℝ (fun y => dist p ((extChartAt I4 (x:M)).symm y))
    {y | height4.h y = 0} (extChartAt I4 (x:M) (x:M))

omit [IsRiemannianManifold I4 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)] in
theorem wallDiff_of_chart (h : (x:M) ∈ (extChartAt I4 (q:M)).source)
    (hd : DifferentiableAt ℝ (fun a => dist p ((extChartAt I4 (q:M)).symm (wall a)))
      (projectWall (extChartAt I4 (q:M) (x:M)))) : WallDiff p x := by
  let φ := extChartAt I4 (x:M)
  let ψ := extChartAt I4 (q:M)
  let S := {y | height4.h y = 0}
  let T := projectWall ∘ ψ ∘ φ.symm
  have hs : S ⊆ range I4 := by
    rw [height4.model]; exact fun _ hy => le_of_eq (Eq.symm hy)
  have hx : (x:M) ∈ φ.source := mem_extChartAt_source _
  have h₁ : DifferentiableWithinAt ℝ T S (φ x) :=
    projectWall.differentiableAt.comp_differentiableWithinAt _
      (((change_smooth hx h).differentiableWithinAt (by norm_num)).mono hs)
  have he : T (φ x) = projectWall (ψ x) := by
    simp only [T,Function.comp_apply,φ.left_inv hx]
  rw [← show T (φ x) = projectWall (extChartAt I4 (q:M) (x:M)) from he] at hd
  have hk : ∀ᶠ z in 𝓝[S] (φ x), dist p (φ.symm z) = dist p (ψ.symm (wall (T z))) := by
    have ht : φ.target ∈ 𝓝[S] (φ x) :=
      nhdsWithin_mono _ hs (extChartAt_target_mem_nhdsWithin (I:=I4) (x:M))
    have h₂ : ContinuousWithinAt φ.symm S (φ x) :=
      (continuousOn_extChartAt_symm (I:=I4) (x:M) _ (φ.map_source hx)).mono_of_mem_nhdsWithin ht
    have h₃ : ψ.source ∈ 𝓝 (φ.symm (φ x)) := by
      rw [φ.left_inv hx]; exact extChartAt_source_mem_nhds' h
    filter_upwards [self_mem_nhdsWithin,ht,h₂.preimage_mem_nhdsWithin h₃] with z hz hz' hq
    have hb : φ.symm z ∈ (I4).boundary M := by
      apply (wall_chart (φ.map_target hz')).mpr
      change φ (φ.symm z) 0 = 0
      rw [φ.right_inv hz']; exact hz
    have h₄ : ψ (φ.symm z) 0 = 0 := (wall_chart (show φ.symm z ∈ ψ.source from hq)).mp hb
    simp only [T,Function.comp_apply,wall_project h₄,ψ.left_inv hq]
  have hm : φ x ∈ S := height4.zero_height x
  have h₄ := mem_of_mem_nhdsWithin hm hk
  exact (hd.comp_differentiableWithinAt _ h₁).congr_of_eventuallyEq hk h₄

end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Metric Manifold Bundle
open scoped NNReal Manifold
namespace BoundaryArea.Four
open Intrinsic Rigidity
local notation "H4" => EuclideanHalfSpace 4
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace H4 M] [IsManifold I4 1 M]

variable [RiemannianBundle (fun x : M => TangentSpace I4 x)]
    [IsRiemannianManifold I4 M]
    [hsmooth : IsContMDiffRiemannianBundle I4 2 (Space 4) (fun x : M => TangentSpace I4 x)]

theorem differentiable_patch (p : (I4).boundary M) :
    ∃ (U : Set (Space 3)) (j : Space 3 → (I4).boundary M) (K : ℝ≥0),
      LipschitzOnWith K j U ∧ IsOpen U ∧ j '' U ∈ 𝓝 p ∧
        ∀ z ∈ U, (j z:M) = (extChartAt I4 (p:M)).symm (wall z) ∧
          (j z:M) ∈ (extChartAt I4 (p:M)).source ∧ extChartAt I4 (p:M) (j z:M) = wall z := by
  classical
  haveI : IsContinuousRiemannianBundle (Space 4) (fun x : M => TangentSpace I4 x) := by
    obtain ⟨g,hg,hi⟩ := hsmooth.exists_contMDiff
    exact ⟨g,hg.continuous,hi⟩
  let φ := extChartAt I4 (p:M)
  obtain ⟨r,hr,K,ht,hK⟩ := chart_lipschitz I4 (p:M)
  let q := projectWall (φ (p:M))
  let U := wall ⁻¹' ball (φ (p:M)) r ∩ ball q 1
  have ho : IsOpen U := (isOpen_ball.preimage wall.continuous).inter isOpen_ball
  have hz : φ (p:M) 0 = 0 := (wall_chart (mem_extChartAt_source (p:M))).mp p.property
  have hq : q ∈ U := by
    refine ⟨?_,mem_ball_self one_pos⟩
    change wall (projectWall (φ (p:M))) ∈ ball (φ (p:M)) r
    rw [wall_project hz]
    exact mem_ball_self hr
  have hU {u : Space 3} (hu : u ∈ U) :
      wall u ∈ ball (φ (p:M)) r ∩ range I4 := ⟨hu.1,wall_range u⟩
  have hbd (u : Space 3) (hu : u ∈ U) : φ.symm (wall u) ∈ (I4).boundary M := by
    have h₀ : wall u ∈ φ.target := ht (hU hu)
    apply (wall_chart (φ.map_target h₀)).mpr
    change φ (φ.symm (wall u)) 0 = 0
    rw [φ.right_inv h₀,wall_zero]
  let j : Space 3 → (I4).boundary M := fun u =>
    if hu : u ∈ U then ⟨φ.symm (wall u),hbd u hu⟩ else p
  have hj {u : Space 3} (hu : u ∈ U) : (j u:M) = φ.symm (wall u) := by
    simp only [j,dif_pos hu]
  refine ⟨U,j,K * ‖wall‖₊,?_,ho,?_,?_⟩
  · intro u hu v hv
    change edist (j u:M) (j v:M) ≤ _
    rw [hj hu,hj hv,ENNReal.coe_mul, mul_assoc]
    exact (hK (hU hu) (hU hv)).trans (mul_le_mul_of_nonneg_left (wall.lipschitz u v) (by positivity))
  · have hφ : ContinuousAt (fun x : (I4).boundary M => φ (x:M)) p :=
      (continuousAt_extChartAt (I:=I4) (p:M)).comp continuous_subtype_val.continuousAt
    have hproj : ContinuousAt (fun x : (I4).boundary M => projectWall (φ (x:M))) p :=
      projectWall.continuous.continuousAt.comp hφ
    have hn : ∀ᶠ x : (I4).boundary M in 𝓝 p, (x:M) ∈ φ.source :=
      continuous_subtype_val.continuousAt.eventually
        (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I:=I4) (p:M)))
    filter_upwards [hn,hproj.preimage_mem_nhds (ho.mem_nhds hq)] with x hx hy
    refine ⟨_,hy,Subtype.ext ?_⟩
    have he : φ (x:M) 0 = 0 := (wall_chart hx).mp x.property
    rw [hj hy,wall_project he,φ.left_inv hx]

  intro z hz'
  have hm := ht (hU hz')
  refine ⟨hj hz',?_,?_⟩
  · rw [hj hz']; exact φ.map_target hm
  · rw [hj hz']; exact φ.right_inv hm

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

variable {p : M} {x q : (I4).boundary M}

local instance aeWallOne : IsManifold I4 1 M := IsManifold.of_le (n:=3) (by norm_num)

local instance aeWallTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)

theorem ae_wallDiff [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (p : M) :
    ∀ᵐ y ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)), WallDiff p y := by
  haveI : (μH[(3:ℝ)] : Measure (Space 3)).IsAddHaarMeasure := by
    simpa [Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space 3):ℝ)] : Measure (Space 3)).IsAddHaarMeasure)
  rw [ae_iff,← image_id (s:={y | ¬ WallDiff p y})]
  apply MetricVolume.null_image_of_local
  intro q _
  obtain ⟨U,j,K,hl,ho,hn,hj⟩ := differentiable_patch q
  let f := fun a => dist p ((extChartAt I4 (q:M)).symm (wall a))
  have hf : LipschitzOnWith K f U := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    change dist (dist p ((extChartAt I4 (q:M)).symm (wall a)))
      (dist p ((extChartAt I4 (q:M)).symm (wall b))) ≤ (K:ℝ) * dist a b
    rw [← (hj a ha).1,← (hj b hb).1]
    exact (dist_dist_dist_le_right p (j a:M) (j b:M)).trans (hl.dist_le_mul a ha b hb)
  have ht : ∀ᵐ a ∂μH[(3:ℝ)], a ∈ U → DifferentiableWithinAt ℝ f U a :=
    hf.ae_differentiableWithinAt_of_mem_of_real
  have hfull : ∀ᵐ y ∂μH[(3:ℝ)], y ∈ j '' U → WallDiff p y := by
    apply null_on_image (P:=WallDiff p) (d:=(3:ℝ)) (by norm_num) hl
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

variable {p : (I4).boundary M} {c : Dir}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {u v : Dir}

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] in
theorem FullPolar.initial_inj (k : FullPolar c A) {l : ℝ} (hl : 0 < l)
    (hu : l • (u:Space 4) ∈ A.toFlow.D) (hv : l • (v:Space 4) ∈ A.toFlow.D)
    (h : ∀ t ∈ Icc 0 l, A.F (t • (u:Space 4)) = A.F (t • (v:Space 4))) : u = v := by
  obtain ⟨f,r,hd,hF,_⟩ := k.localDisk
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp hF.near
  let t := min ε l / 2
  have ht : 0 < t := half_pos (lt_min hε hl)
  have ht' : t < min ε l := half_lt_self (lt_min hε hl)
  have htl : t ≤ l := (ht'.trans_le (min_le_right _ _)).le
  have hm (w : Dir) (hw : l • (w:Space 4) ∈ A.toFlow.D) : t • (w:Space 4) ∈ f.T := by
    apply hb
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul,Angle.unit,Real.norm_of_nonneg ht.le,mul_one]
      exact ht'.trans_le (min_le_left _ _)
    have h₁ := A.toFlow.star _ hw.1 (t/l) ⟨div_nonneg ht.le hl.le,(div_le_one hl).mpr htl⟩
    rwa [smul_smul,div_mul_cancel₀ _ hl.ne'] at h₁
  have ht₁ := h t ⟨ht.le,htl⟩
  rw [hF.agrees (hm u hu),hF.agrees (hm v hv)] at ht₁
  have eq := hd.2.2.1.injOn (hm u hu) (hm v hv) ht₁
  exact Subtype.ext (smul_right_injective (Space 4) ht.ne' eq)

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

variable {p : (I4).boundary M} {c : Dir}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {u v : Dir}

theorem FullPolar.unique_of_diff (k : FullPolar c A) (hc : (height4.boundaryForm M).lower 1)
    (hx : WallDiff (p:M) x) (hu : Hits A.toFlow u x) (hv : Hits A.toFlow v x) : u = v := by
  haveI : IsContMDiffRiemannianBundle I4 (↑(3:ℕ)) (Space 4)
      (fun y : M => TangentSpace I4 y) := by norm_num; infer_instance
  obtain ⟨g,he,hg,hm⟩ := chart_extension (k:=3) (by decide) x
  have hg' : ContDiffAt ℝ 3 g (extChartAt I4 (x:M) (x:M)) := by simpa using hg
  obtain ⟨d⟩ := normal_disk hm hg'
  let l := dist (p:M) (x:M)
  let β := fun (θ : Dir) (s : ℝ) => A.F ((l-s) • (θ:Space 4))
  have hl : 0 < l := hu.1
  have hseg (θ : Dir) (hθ : Hits A.toFlow θ x) : UnitSegment (β θ) l :=
    hθ.unit.backwards le_rfl le_rfl
  have h₀ (θ : Dir) (hθ : Hits A.toFlow θ x) : β θ 0 = (x:M) := by
    simp only [β,l,sub_zero,hθ.2.2]
  have h₁ (θ : Dir) : β θ l = (p:M) := by simp only [β,sub_self,zero_smul,A.origin]
  unfold WallDiff at hx
  have hlast (θ : Dir) (hθ : Hits A.toFlow θ x) :=
    d.last_direction he hg' height4.model (height4.zero_height x)
      (height_bent hc x he hm) hl (hseg θ hθ) (h₀ θ hθ) (h₁ θ) _ hx.hasFDerivWithinAt
  obtain ⟨w,hw,hw',ha,hw₀⟩ := hlast u hu
  obtain ⟨z,hz,hz',hb,hz₀⟩ := hlast v hv
  have heq := inward_unique hm.pos hw hz hw' hz' (fun a h => neg_injective ((ha a h).symm.trans (hb a h)))
  subst z
  have hin : MapsTo (β u) (Ioo 0 l) ((I4).interior M) := by
    intro s hs
    exact (beam_inside (A:=A) (θ:=u) (wall_short hc) hl hu.2.1
      (s:=l-s) ⟨sub_pos.mpr hs.2,sub_lt_self l hs.1⟩).2
  have happ := segment_unique (I:=I4) (hseg u hu) (hseg v hv) hin (hw₀.trans hz₀.symm)
  apply k.initial_inj hl hu.2.1 hv.2.1
  intro t ht
  have ht' : l-t ∈ Icc 0 l := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  simpa only [β,sub_sub_cancel] using happ ht'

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

variable {p : (I4).boundary M} {c : Dir}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {u v : Dir}

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem FullPolar.single_ae (k : FullPolar c A) (hc : (height4.boundaryForm M).lower 1) :
    ∀ᵐ y ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)), {θ : Dir | Hits A.toFlow θ y}.Subsingleton := by
  filter_upwards [ae_wallDiff (p:M)] with y hy
  exact fun _ hu _ hv => k.unique_of_diff hc hy hu hv

/-- 固定极点，正则出口的像覆盖三维 Hausdorff 测度下几乎所有边界点。 -/
theorem ExitCoordinates.full (e : ExitCoordinates M)
    (hc : (height4.boundaryForm M).lower 1) (c : Dir) (p : (I4).boundary M) :
    ∀ᵐ x ∂(μH[(3:ℝ)] : Measure ((I4).boundary M)),
      x ∈ landing hc c (e.matrixAt hc c) p '' regularDirs (e.matrixAt hc c) p :=
  e.full_of_unique hc c p ((polarAt_full hc c p).single_ae hc)

end BoundaryArea.Four
end
