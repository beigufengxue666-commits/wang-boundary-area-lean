import Eight.InteriorParts
attribute [local irreducible] Matrix.detRowAlternating

/-! ## SideTrace -/
/-! ## SideJet -/
/-! 切向散度通过乘以单位法向的高度分量化为环境散度。 -/
noncomputable section
set_option maxHeartbeats 1200000
open ContinuousLinearMap Set Filter Topology
namespace BoundaryArea.Neumann
open LC Fermi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} (p : Frame (Fin m) E) {g : E → Form E} {X Y : E → E} {x : E} {h : E →L[ℝ] ℝ}

def horizontal (g : E → Form E) (h : E →L[ℝ] ℝ) (Y : E → E) (x : E) :=
  (-h (outer g h x)) • Y x

def tanDiv (g : E → Form E) (h : E →L[ℝ] ℝ) (Y : E → E) (x : E) :=
  divAt p (gamma g) Y x - g x (outer g h x) (field (gamma g) Y x (outer g h x))

theorem side_regular (hg : MetricAt g x) (hh : h ≠ 0) (hX : ContDiffAt ℝ 1 X x) :
    ContDiffAt ℝ 1 (side g (outer g h) X) x := by
  have hn : ContDiffAt ℝ 1 (outer g h) x := ((inward_smooth hg hh).of_le (by norm_num)).neg
  have hl : ContDiffAt ℝ 1 (normalValue g (outer g h) X) x :=
    (((hg.smooth.of_le (by norm_num)).clm_apply hn).clm_apply hX)
  exact hl.smul (hX.sub (hl.smul hn))

theorem side_tangent (hg : MetricAt g x) (hh : h ≠ 0) (X : E → E) :
    h (side g (outer g h) X x) = 0 := by
  apply (outer_zero hg hh _).mp
  rw [side,map_smul,map_sub,map_smul,(outer_unit hg hh).self_of_nhds]
  simp only [normalValue,smul_eq_mul,mul_one,sub_self,mul_zero]

theorem horizontal_regular (hg : MetricAt g x) (hh : h ≠ 0) (hY : ContDiffAt ℝ 1 Y x) :
    ContDiffAt ℝ 1 (horizontal g h Y) x := by
  have hn : ContDiffAt ℝ 1 (outer g h) x := ((inward_smooth hg hh).of_le (by norm_num)).neg
  exact (h.contDiff.contDiffAt.comp x hn).neg.smul hY

omit [FiniteDimensional ℝ E] in
theorem tr_div_smul {a : E → ℝ} (ha : DifferentiableAt ℝ a x) (hY : DifferentiableAt ℝ Y x) :
    divAt p (gamma g) (fun y => a y • Y y) x =
      a x * divAt p (gamma g) Y x + fderiv ℝ a x (Y x) := by
  simp only [divAt,field,nabla,map_add,map_smul,smul_eq_mul,tr_cut p ha hY]
  ring

theorem horizontal_div (hg : MetricAt g x) (hh : h ≠ 0) (hY : DifferentiableAt ℝ Y x)
    (ht : ∀ᶠ y in 𝓝 x, h (Y y) = 0) :
    divAt p (gamma g) (horizontal g h Y) x =
      -h (outer g h x) * tanDiv p g h Y x := by
  let N := outer g h
  let a := fun y => -h (N y)
  have hn : DifferentiableAt ℝ N x := outer_diff hg hh
  have hd : HasFDerivAt a (-(h.comp (fderiv ℝ N x))) x :=
    (h.hasFDerivAt.comp x hn.hasFDerivAt).neg
  have hh₀ : h (field (gamma g) N x (Y x)) = 0 :=
    (outer_zero hg hh _).mp (normal_kill hg hn (outer_unit hg hh) (Y x))
  rw [field,nabla_apply,map_add] at hh₀
  have he : h ∘ Y =ᶠ[𝓝 x] (fun _ => 0) := ht
  have hh₁ : h (fderiv ℝ Y x (N x)) = 0 := by
    have he' := (h.hasFDerivAt.comp x hY.hasFDerivAt).fderiv
    rw [he.fderiv_eq,fderiv_const_apply] at he'
    exact congrArg (fun L : E →L[ℝ] ℝ => L (N x)) he'.symm
  have ha : h (N x) * g x (N x) (field (gamma g) Y x (N x)) =
      h (field (gamma g) Y x (N x)) := by
    have h₁ : -((spanNorm g h x)⁻¹ * h (N x)) = 1 :=
      (outer_pair hg.pos (h:=h) (N x)).symm.trans (outer_unit hg hh).self_of_nhds
    rw [show g x (N x) _ = _ from outer_pair hg.pos (h:=h) (field (gamma g) Y x (N x))]
    linear_combination h (field (gamma g) Y x (N x)) * h₁
  change divAt p (gamma g) (fun y => a y • Y y) x = -h (N x) *
    (divAt p (gamma g) Y x - g x (N x) (field (gamma g) Y x (N x)))
  rw [tr_div_smul p hd.differentiableAt hY,hd.fderiv,neg_apply,comp_apply,
    neg_mul, neg_mul, mul_sub,ha,field,nabla_apply,map_add,hh₁,hg.symm (N x) (Y x)]
  linarith

end BoundaryArea.Neumann
end

/-! ## WallMove -/
/-! 边界两图中，切向场只需在边界上的芽相容。沿切向直线比较一阶导数。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance wallMoveTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}

variable {X Y : E → E} {b : (I8).boundary M}

def sideField (g : E → Form E) (f : E → ℝ) := side g (outer g height8.h) (grad g f)

omit [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)] in
theorem Covers.side_move (h : Covers u p (b:M) g f) (k : Covers u q (b:M) G F) :
    sideField G F (φ q b) = tangentCoordChange I8 p q b (sideField g f (φ p b)) := by
  unfold sideField side normalValue
  rw [h.outer_move k,h.grad_move k,← h.pair k,map_smul,map_sub,map_smul]

theorem Covers.tangent_move (h : Covers u p (b:M) g f) (k : Covers u q (b:M) G F)
    (hx : DifferentiableAt ℝ X (φ p b)) (hy : DifferentiableAt ℝ Y (φ q b))
    (hm : ∀ y : (I8).boundary M, Covers u p (y:M) g f → Covers u q (y:M) G F →
      Y (φ q y) = tangentCoordChange I8 p q y (X (φ p y))) (v : E) (hv : height8.h v = 0) :
    field (gamma G) Y (φ q b) (tangentCoordChange I8 p q b v) =
      tangentCoordChange I8 p q b (field (gamma g) X (φ p b) v) := by
  let z := φ p (b:M)
  let T := φ q ∘ (φ p).symm
  let L := tangentCoordChange I8 p q (b:M)
  have h₀ : T z = φ q b := by
    unfold T z
    rw [Function.comp_apply,(φ p).left_inv h.source]
  have hz : z ∈ S := mem_range_self _
  have ht : Tendsto (φ p).symm (𝓝[S] z) (𝓝 (b:M)) :=
    (map_extChartAt_symm_nhdsWithin_range' h.source).le
  let l := fun r : ℝ => z + r • v
  have hv₀ : z = l 0 := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hl₀ (r) : height8.h (l r) = 0 := by
    have hb : height8.h z = 0 := (wall_chart h.source).mp b.property
    rw [show l r = z + r • v from rfl,map_add,map_smul,hv,smul_zero,add_zero,hb]
  have hs : ∀ᶠ r in 𝓝 0, l r ∈ S := by
    rw [height8.model]
    exact Eventually.of_forall fun r => (hl₀ r).ge
  have hl' : Tendsto l (𝓝 0) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [hv₀]; exact hl.continuousAt,hs⟩
  have h₁ : (Y ∘ T) ∘ l =ᶠ[𝓝 0] (fun y => fderivWithin ℝ T S y (X y)) ∘ l := by
    filter_upwards [hl'.eventually (ht.eventually h.near),hl'.eventually (ht.eventually k.near),
      hl'.eventually (extChartAt_target_mem_nhdsWithin' h.source)] with r hr kr ht'
    have he := (φ p).right_inv ht'
    have hb : (φ p).symm (l r) ∈ (I8).boundary M := by
      rw [wall_chart hr.source,he]
      exact hl₀ r
    have ha := hm ⟨_,hb⟩ hr kr
    simp only [tangentCoordChange_def,he] at ha
    exact ha
  have hd : HasFDerivWithinAt T L S z :=
    hasFDerivWithinAt_tangentCoordChange ⟨h.source,k.source⟩
  have hy' := hy.hasFDerivAt.hasFDerivWithinAt (s:=S)
  rw [← h₀] at hy'
  have ha := hy'.comp z hd (show MapsTo T S S from fun _ _ => mem_range_self _)
  have hb := (change_smooth h.source k.source).fderivWithin_right (m:=2)
    (I8).uniqueDiffOn (by norm_num) hz
  have hd' := ((hb.differentiableWithinAt (by norm_num)).hasFDerivWithinAt).clm_apply
    (hx.hasFDerivAt.hasFDerivWithinAt (s:=S))
  have hD := (ha.comp_hasDerivAt_of_eq 0 hl hs hv₀).unique
    ((hd'.comp_hasDerivAt_of_eq 0 hl hs hv₀).congr_of_eventuallyEq h₁)
  rw [h₀] at hD
  change fderiv ℝ Y (φ q b) (L v) = L (fderiv ℝ X z v) +
      fderivWithin ℝ (fderivWithin ℝ T S) S z v (X z) at hD
  have hc := connection_change_on h.source k.source v (X z)
  dsimp only at hc
  rw [gamma_extension h.metric (I8).uniqueDiffOn hz h.atPoint,
    gamma_extension k.metric (I8).uniqueDiffOn (show φ q (b:M) ∈ S from mem_range_self _) k.atPoint] at hc
  change fderiv ℝ Y (φ q b) (L v) + gamma G (φ q b) (L v) (Y (φ q b)) =
    L (fderiv ℝ X z v + gamma g z v (X z))
  rw [hD,hm b h k,add_assoc,map_add]
  exact congrArg (fun w => L (fderiv ℝ X z v) + w) hc

end Problem

end BoundaryArea.Eight
end

/-! ## TangTrace -/
/-! 在相邻坐标中比较切空间的迹。 -/

noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
local instance tangTraceTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Problem
open Neumann
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
variable {p q x : M} {u : Potential M} {g G : E → Form E} {f F : E → ℝ}


variable {b : (I8).boundary M}

theorem side_field_regular {z : E} (hg : MetricAt g z) (hf : ContDiffAt ℝ 3 f z) :
    ContDiffAt ℝ 1 (sideField g f) z :=
  side_regular hg height8.nonzero ((grad_regular hg hf).of_le (by norm_num))

theorem Covers.tan_move (h : Covers u p (b:M) g f) (k : Covers u q (b:M) G F) :
    tanDiv coord G height8.h (sideField G F) (φ q b) =
      tanDiv coord g height8.h (sideField g f) (φ p b) := by
  let z := φ p (b:M)
  let w := φ q (b:M)
  let N := outer g height8.h z
  let P := outer G height8.h w
  let A := field (gamma g) (sideField g f) z
  let D := field (gamma G) (sideField G F) w
  let L := tangentCoordChange I8 p q (b:M)
  have hn : P = L N := h.outer_move k
  have hm (v) : G w P (L v) = g z N v := by rw [hn]; exact (h.pair k _ _).symm
  have hu : g z N N = 1 := (outer_unit h.atPoint height8.nonzero).self_of_nhds
  have htr : coord.tr (D - (G w P).smulRight (D P)) =
      coord.tr (A - (g z N).smulRight (A N)) := by
    apply h.trace_move k
    intro v
    have hv : height8.h (v - g z N v • N) = 0 := by
      apply (outer_zero h.atPoint height8.nonzero _).mp
      change g z N _ = 0
      rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self]
    have ht := h.tangent_move k
      ((side_field_regular h.atPoint h.smooth).differentiableAt le_rfl)
      ((side_field_regular k.atPoint k.smooth).differentiableAt le_rfl)
      (fun _ h₁ h₂ => h₁.side_move h₂) _ hv
    change D (L (v - g z N v • N)) = L (A (v - g z N v • N)) at ht
    change (D - (G w P).smulRight (D P)) (L v) = L ((A - (g z N).smulRight (A N)) v)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,hm]
    rw [map_sub L,map_smul L,← hn,map_sub D,map_smul D,map_sub A,map_smul A] at ht
    exact ht
  rw [map_sub,map_sub,Neumann.Frame.rank_one,Neumann.Frame.rank_one] at htr
  exact htr

theorem Covers.along (hc : (height8.boundaryForm M).lower 1)
    (h : Covers u p (b:M) g f) :
    alongWall hc u b = tanDiv coord g height8.h (sideField g f) (φ p b) := by
  rw [← h.tan_move (covers_wall hc u b),tanDiv,divAt]
  rw [(wallFrame (wallG_agrees hc b)).split coord,add_sub_cancel_left]
  rfl

end Problem

end BoundaryArea.Eight
end

/-! ## WallSum -/
/-! 切向偏导数的和按七维体积积分为零。 -/

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
open Set Filter Topology MeasureTheory
namespace BoundaryArea.Eight.Body
open LC Intrinsic Neumann Problem
local notation "E" => Space 8
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
local notation "S" => range I8
variable {W : E → E}

def wallTrace (W : E → E) (y : Space 7) : ℝ := ∑ i : Fin 7, delta W i.succ (wall y)

theorem wall_partial (hw : ContDiff ℝ 1 W) (i : Fin 7) (y : Space 7) :
    fderiv ℝ (fun z => coord.a i.succ (W (wall z))) y (ExitProjection.axis i) =
      delta W i.succ (wall y) := by
  simpa only [fill_apply,zero_smul,zero_add] using delta_wall hw i (0,y)

theorem integral_wall_zero (hw : ContDiff ℝ 1 W) (hk : HasCompactSupport W) :
    (∫ y, wallTrace W y ∂volume) = 0 := by
  let A := fun i : Fin 7 => fun z => coord.a i.succ (W (wall z))
  have ha (i) : ContDiff ℝ 1 (A i) := (coord.a i.succ).contDiff.comp (hw.comp wall.contDiff)
  have hc (i) : HasCompactSupport (A i) := by
    simpa only [fill_apply,zero_smul,zero_add,A] using
      slice_compact (A:=fun z => coord.a i.succ (W z))
        (hk.comp_left (g:=coord.a i.succ) (map_zero _)) 0
  have hi (i) : Integrable (fun y => fderiv ℝ (A i) y (ExitProjection.axis i)) volume :=
    (((ha i).continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc i).fderiv_apply ℝ (ExitProjection.axis i))
  have he (y) : wallTrace W y = ∑ i : Fin 7, fderiv ℝ (A i) y (ExitProjection.axis i) :=
    Finset.sum_congr rfl fun i _ => (wall_partial hw i y).symm
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ => integral_partial_zero (ha i) (hc i) _

theorem wall_trace_full (hw : ContDiff ℝ 1 W) {y : Space 7}
    (hh : ∀ᶠ t in 𝓝[S] (wall y), height8.h (W t) = 0) :
    wallTrace W y = coord.tr (fderiv ℝ W (wall y)) := by
  have h₀ := (I8).uniqueDiffOn (wall y) (wall_range y)
  have hd := (height8.h.hasFDerivAt.comp (wall y)
    ((hw.differentiable le_rfl) (wall y)).hasFDerivAt).hasFDerivWithinAt (s:=S)
  have he : height8.h ∘ W =ᶠ[𝓝[S] (wall y)] (fun _ => 0) := hh
  have hz := hd.fderivWithin h₀
  rw [he.fderivWithin_eq_of_mem (wall_range y),
    (hasFDerivWithinAt_const (0:ℝ) _ S).fderivWithin h₀] at hz
  have h₁ : coord.a 0 (fderiv ℝ W (wall y) (coord.e 0)) = 0 := by
    rw [a_height]
    exact congrArg (fun L : E →L[ℝ] ℝ => L (coord.e 0)) hz.symm
  rw [Neumann.Frame.value,Fin.sum_univ_succ,h₁,zero_add]
  rfl

theorem wall_trace_vanish (hw : ContDiff ℝ 1 W) {y : Space 7}
    (hh : W =ᶠ[𝓝[S] (wall y)] fun _ => 0) : wallTrace W y = 0 := by
  have h₀ := (I8).uniqueDiffOn (wall y) (wall_range y)
  have hz := ((hw.differentiable le_rfl) (wall y)).hasFDerivAt.hasFDerivWithinAt (s:=S)
    |>.fderivWithin h₀
  rw [hh.fderivWithin_eq_of_mem (wall_range y),
    (hasFDerivWithinAt_const (0:E) _ S).fderivWithin h₀] at hz
  simp only [wallTrace,delta,← hz,ContinuousLinearMap.zero_apply,map_zero,Finset.sum_const_zero]

theorem wall_weighted {a : E → ℝ} {g : E → Form E} {Y : E → E} {y : Space 7}
    (hw : ContDiff ℝ 1 W) (hg : MetricAt g (wall y))
    (hp : 0 < (gram coord (g (wall y))).det)
    (hY : ContDiffAt ℝ 1 Y (wall y)) (ht : ∀ᶠ z in 𝓝 (wall y), height8.h (Y z) = 0)
    (ha : DifferentiableWithinAt ℝ a S (wall y))
    (he : W =ᶠ[𝓝[S] (wall y)] fun z => a z • volumeDensity coord g z • horizontal g height8.h Y z) :
    wallTrace W y = Real.sqrt (minor g (wall y)).det *
      (a (wall y) * tanDiv coord g height8.h Y (wall y) +
        fderivWithin ℝ a S (wall y) (Y (wall y))) := by
  let z := wall y
  let Z := horizontal g height8.h Y
  have hZ : DifferentiableAt ℝ Z z :=
    (horizontal_regular hg height8.nonzero hY).differentiableAt le_rfl
  have hV : DifferentiableAt ℝ (fun t => volumeDensity coord g t • Z t) z :=
    ((density_regular coord (hg.smooth.of_le (by norm_num)) hp).differentiableAt le_rfl).smul hZ
  have h₀ := (I8).uniqueDiffOn (wall y) (wall_range y)
  have hD := ha.hasFDerivWithinAt.smul hV.hasFDerivAt.hasFDerivWithinAt
  have hh : ∀ᶠ t in 𝓝[S] z, height8.h (W t) = 0 := by
    filter_upwards [he,ht.filter_mono nhdsWithin_le_nhds] with t he' ht'
    simp only [he',horizontal,map_smul,ht',smul_zero]
  rw [wall_trace_full hw hh]
  have hd := hD.congr_of_eventuallyEq he (he.eq_of_nhdsWithin (wall_range y))
  have hder := (hd.fderivWithin h₀).symm.trans
    (((hw.differentiable le_rfl) (wall y)).hasFDerivAt.hasFDerivWithinAt.fderivWithin h₀)
  have hm := flux_density (g:=g) (z:=wall y) hg.pos (outer g height8.h (wall y))
  rw [(outer_unit hg height8.nonzero).self_of_nhds,mul_one] at hm
  have hdiv := tr_density coord hg hp hZ
  rw [horizontal_div coord hg height8.nonzero (hY.differentiableAt le_rfl) ht] at hdiv
  rw [← hder,map_add,map_smul,Neumann.Frame.rank_one,smul_eq_mul,hdiv,hm]
  simp only [Z,horizontal,map_smul,smul_eq_mul]
  ring

end BoundaryArea.Eight.Body
end

/-! ## WallTest -/
/-! 闭边界的切向散度积分。 -/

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
local instance wallTestTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


namespace Body
open Neumann Problem
local notation "φ" => extChartAt I8
local notation "S" => range I8
local notation "E" => Space 8
local notation "B" => (ModelWithCorners.boundary (I:=I8) M)
variable [MeasurableSpace M] [BorelSpace M] [Nonempty ((I8).boundary M)]
variable {p x : M} {g : E → Form E} {u : Potential M} {f : E → ℝ}

open ExitCoordinates
variable (hc : (height8.boundaryForm M).lower 1) {a : M → ℝ} {b : (I8).boundary M}

def faceTerm (u : Potential M) (a : M → ℝ) : B → ℝ :=
  term Subtype.val (alongWall hc u) (sideCenter hc u) a

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M]
    [Nonempty ((I8).boundary M)] in
theorem term_face_chart (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a) (h : Covers u p (b:M) g f) :
    faceTerm hc u a b = a b * tanDiv coord g height8.h (sideField g f) (φ p b) +
      fderivWithin ℝ (rep a p) S (φ p b) (sideField g f (φ p b)) := by
  have h₁ : sideCenter hc u b = tangentCoordChange I8 p b b (sideField g f (φ p b)) :=
    h.side_move (covers_wall hc u b)
  unfold faceTerm term
  rw [h.along hc,h₁,scalar_move ha h.source (mem_extChartAt_source (I:=I8) (b:M))]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M]
    [Nonempty ((I8).boundary M)] [IsManifold I8 3 M] [IsContMDiffRiemannianBundle I8 3 (Space 8)
      (fun y : M => TangentSpace I8 y)] [RiemannianBundle (fun y : M => TangentSpace I8 y)] in
theorem tan_continuous {z : E} (hg : MetricAt g z) (hf : ContDiffAt ℝ 3 f z) :
    ContinuousAt (tanDiv coord g height8.h (sideField g f)) z := by
  have hX := side_field_regular hg hf
  have h₁ : ContinuousAt (fderiv ℝ (sideField g f)) z :=
    (hX.fderiv_right (m:=0) (by simp)).continuousAt
  have h₂ : ContinuousAt (field (gamma g) (sideField g f)) z :=
    h₁.add ((flip_regular hg).continuousAt.clm_apply hX.continuousAt)
  have hn := (outer_diff hg height8.nonzero).continuousAt
  exact (div_continuous hg hX).sub
    ((hg.smooth.continuousAt.clm_apply hn).clm_apply (h₂.clm_apply hn))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M]
    [Nonempty ((I8).boundary M)] in
theorem term_face_continuous (u : Potential M) (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a) :
    Continuous (faceTerm hc u a) := by
  rw [continuous_iff_continuousAt]
  intro b
  have h := covers_wall hc u b
  let T := fun y : (I8).boundary M => φ (b:M) (y:M)
  have hp : ContinuousAt T b :=
    (continuousAt_extChartAt (I:=I8) (b:M)).comp continuous_subtype_val.continuousAt
  have ht : Tendsto T (𝓝 b) (𝓝[S] (T b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall fun _ => mem_range_self _⟩
  have hf := (rep_regular ha h.source).fderivWithin_right (m:=0)
    (I8).uniqueDiffOn (by norm_num) (mem_range_self _)
  have hd : ContinuousAt (fun y => fderivWithin ℝ (rep a (b:M)) S (T y)) b :=
    hf.continuousWithinAt.tendsto.comp ht
  have ha' : Continuous (fun x : (I8).boundary M => a (x:M)) := ha.continuous.comp continuous_subtype_val
  have hv := (ha'.continuousAt.mul
    ((tan_continuous h.atPoint h.smooth).comp (f:=T) hp)).add
      (hd.clm_apply ((side_field_regular h.atPoint h.smooth).continuousAt.comp (f:=T) hp))
  apply hv.congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.eventually h.near] with y hy
  exact term_face_chart hc ha hy

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M]
    [Nonempty ((I8).boundary M)] in
theorem term_face_zero (u : Potential M) (hx : (b:M) ∉ tsupport a) :
    faceTerm hc u a b = 0 := by
  unfold faceTerm term
  rw [d_zero hx (mem_extChartAt_source _),image_eq_zero_of_notMem_tsupport hx,
    zero_mul,ContinuousLinearMap.zero_apply,zero_add]

def correction (g : E → Form E) (f : E → ℝ) :=
  horizontal g height8.h (sideField g f)

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I8 M] in
theorem face_trace {W : E → E} (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f)
    (hw : ContDiff ℝ 1 W) (he : EqOn W (localized p g (correction g f) a) S) (y : Space 7) :
    wallTrace W y = (face p).indicator (fun t => Real.sqrt (minor (metricIn I8 p) (wall t)).det *
        faceTerm hc u a (surfaceMap p t)) y := by
  have ht : tsupport a ⊆ (φ p).source := fun _ hy => (hs _ hy).source
  have hW := he.eventuallyEq_of_mem (show S ∈ 𝓝[S] (wall y) from self_mem_nhdsWithin)
  by_cases hm : wall y ∈ φ p '' tsupport a
  · obtain ⟨x,hx,hxy⟩ := hm
    have h := hs x hx
    have hy : y ∈ face p := show wall y ∈ (φ p).target from hxy ▸ (φ p).map_source h.source
    have hv : (surfaceMap p y:M) = x := by rw [surface_val p hy,← hxy,(φ p).left_inv h.source]
    have hb : Covers u p (surfaceMap p y:M) g f := hv.symm ▸ h
    have hd := (rep_regular ha h.source).differentiableWithinAt (by norm_num)
    have hg := h.atPoint
    have hp := gram_at h
    have hf := side_field_regular h.atPoint h.smooth
    rw [hxy] at hd hg hp hf
    have hz : ∀ᶠ z in 𝓝 (wall y), height8.h (sideField g f z) = 0 := by
      filter_upwards [hg.eventually] with z ht'
      exact side_tangent ht' height8.nonzero _
    have hh := hW.trans (localized_on (show wall y ∈ (φ p).target from hy))
    have hM : minor g (wall y) = minor (metricIn I8 p) (wall y) := by
      unfold minor
      rw [h.metric (wall_range y)]
    rw [wall_weighted hw hg hp hf hz hd hh,indicator_of_mem hy,hM,
      term_face_chart hc ha hb,surface_coord p hy,surface_val p hy]
    rfl
  have hn : wall y ∉ tsupport (localized p g (correction g f) a) :=
    fun hy => hm ((localized_support ht).2 hy)
  rw [wall_trace_vanish hw (hW.trans ((notMem_tsupport_iff_eventuallyEq.mp hn).filter_mono
    nhdsWithin_le_nhds))]
  by_cases hy : y ∈ face p
  · have hn' : (surfaceMap p y:M) ∉ tsupport a := fun h => hm ⟨_,h,surface_coord p hy⟩
    rw [indicator_of_mem hy,term_face_zero hc u hn',mul_zero]
  rw [indicator_of_notMem hy]


theorem local_face_integral (ha : ContMDiff I8 𝓘(ℝ,ℝ) 3 a)
    (hs : ∀ x ∈ tsupport a, Covers u p x g f) :
    (∫ x, faceTerm hc u a x ∂surface B) = 0 := by
  have hX (x) (hx : x ∈ tsupport a) : ContDiffAt ℝ 1 (correction g f) (φ p x) :=
    horizontal_regular (hs x hx).atPoint height8.nonzero
      (side_field_regular (hs x hx).atPoint (hs x hx).smooth)
  obtain ⟨hr,hk⟩ := localized_regular ha hs hX
  rw [height8.model] at hr
  obtain ⟨W,hW,hkW,he⟩ := extend_compact hr hk
  change EqOn W _ {x | 0 ≤ height8.h x} at he
  rw [← height8.model] at he
  have h := integral_wall_zero hW hkW
  have hf : Density.mass B = Density.factor • surface B := by
    simp only [Density.mass,surface,Nat.cast_ofNat]
  have hz (x : B) (hx : (x:M) ∉ (φ p).source) : faceTerm hc u a x = 0 :=
    term_face_zero hc u (fun ht => hx (hs _ ht).source)
  simp_rw [face_trace hc ha hs hW he] at h
  rw [integral_indicator (face_open p).measurableSet,
    ← integral_face hc p (term_face_continuous hc u ha).measurable,hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:={x : B | (x:M) ∈ (φ p).source}) hz,
    integral_smul_nnreal_measure] at h
  exact smul_right_injective ℝ Density.factor_pos.ne' (h.trans (smul_zero _).symm)

theorem local_surface (u : Potential M) :
    LocalTest (Test (surface B) Subtype.val (alongWall hc u) (sideCenter hc u) (fun _ => 0)) := by
  intro p
  obtain ⟨g,f,h⟩ := covers_exists hc u p
  refine ⟨{x | Covers u p x g f},h.near,?_⟩
  intro a ha hs
  have ha' : ContMDiff I8 𝓘(ℝ,ℝ) 3 a := ha.of_le ENat.LEInfty.out
  have hs' : ∀ x ∈ tsupport a, Covers u p x g f := fun _ hx => hs hx
  haveI : CompactSpace B := by
    have h : IsClosed ((I8).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I8 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp h.isCompact
  haveI := (finiteCharts M).finite
  refine ⟨(term_face_continuous hc u ha').integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),?_,?_⟩
  · simp
  simp only [mul_zero,integral_zero]
  exact local_face_integral hc ha' hs'

variable [IsManifold I8 ∞ M]

theorem surface_parts : SurfaceParts hc := by
  intro u
  obtain ⟨hi,_,he⟩ := test_integral (local_surface hc u)
  rw [integral_zero] at he
  exact ⟨hi,he⟩

theorem intrinsic_parts : ByParts hc (physical M) :=
  by_parts_surface hc (surface_parts hc)

end Body


end BoundaryArea.Eight
end

/-! ## OnlyTest -/
/-! 使用归一化度量及其自然体积的齐次 Neumann 正交补条件。 -/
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
local instance homDensityTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


open Neumann Problem
variable [IsManifold I8 ∞ M] [Nonempty ((I8).boundary M)]
variable {k : ℝ}

def DensityTest (hc : (height8.boundaryForm M).lower 1) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  OnlyConstants (Problem.image hc (Body.physical_inside (M:=M)))

theorem density_of_test (hc : (height8.boundaryForm M).lower 1) (h : DensityTest hc) :
    DensityProblem hc := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  exact ⟨Body.physical M,Body.physical_inside,Body.physical_finite,Body.intrinsic_parts hc,h⟩

def scaledDensityTest (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M]
    [IsManifold I8 3 M] [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    (hk : 0 < k) : Prop :=
  let hs := Rescale.smooth (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  ∀ hc : (height8.boundaryForm M).lower 1, DensityTest hc

theorem spectrum_of_density_test (hk : 0 < k) (hr : RicciSign I8 M)
    (hc : (height8.boundaryForm M).lower k) (h : scaledDensityTest M hk) : scaledSpectrum M hk := by
  apply spectrum_of_problem hk hr hc
  have hs := Rescale.smooth (M:=M) hk
  have hi := Rescale.riemannian (M:=M) hk
  letI := Rescale.bundle (M:=M) hk
  letI := Rescale.distance M hk
  letI : IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y) := hs
  letI : IsRiemannianManifold I8 M := hi
  exact fun h' => density_of_test h' (h h')


end BoundaryArea.Eight
end

