import Eight.Split
import Eight.Face

/-! 半空间上的普通散度公式，右端的负号来自坐标第一分量向内。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16384
open Set Filter Topology MeasureTheory
namespace BoundaryArea.Eight.Body
open LC Intrinsic Neumann Problem
local notation "E" => Space 8
local notation "P" => ℝ × Space 7

theorem closed_fill : IsClosedEmbedding fill :=
  (show Function.LeftInverse cut fill from cut_fill).isClosedEmbedding cut.continuous fill.continuous

theorem slice_compact {A : E → ℝ} (ha : HasCompactSupport A) (r : ℝ) :
    HasCompactSupport (fun z : Space 7 => A (fill (r,z))) := by
  have h : IsClosedEmbedding (fun z : Space 7 => (r,z)) :=
    (show Function.LeftInverse Prod.snd (fun z : Space 7 => (r,z)) from fun _ => rfl).isClosedEmbedding
      continuous_snd (continuous_const.prodMk continuous_id)
  exact (ha.comp_isClosedEmbedding closed_fill).comp_isClosedEmbedding h

theorem slice_limit {A : E → ℝ} (ha : HasCompactSupport A) (z : Space 7) :
    Tendsto (fun r : ℝ => A (fill (r,z))) atTop (𝓝 0) := by
  have h : IsClosedEmbedding (fun r : ℝ => (r,z)) :=
    (show Function.LeftInverse Prod.fst (fun r : ℝ => (r,z)) from fun _ => rfl).isClosedEmbedding
      continuous_fst (continuous_id.prodMk continuous_const)
  have hs : HasCompactSupport (fun r : ℝ => A (fill (r,z))) :=
    (ha.comp_isClosedEmbedding closed_fill).comp_isClosedEmbedding h
  obtain ⟨K,hK⟩ := hs.isCompact.bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop K] with r hr
  exact (image_eq_zero_of_notMem_tsupport (fun ht => hr.not_ge (hK ht))).symm

def delta (V : E → E) (i : Fin 8) (z : E) := coord.a i (fderiv ℝ V z (coord.e i))

variable {V : E → E}

theorem delta_integrable (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (i : Fin 8) :
    Integrable (fun x => delta V i (fill x)) (upHalf volume) := by
  have hd : Continuous (fderiv ℝ V) := hv.continuous_fderiv le_rfl
  have he : Continuous (delta V i) :=
    (coord.a i).continuous.comp (hd.clm_apply continuous_const)
  have hk : HasCompactSupport (delta V i) :=
    (hc.fderiv_apply ℝ (coord.e i)).comp_left (g:=coord.a i) (map_zero _)
  exact (fill_half.integrable_comp he.aestronglyMeasurable).mpr
    (he.integrable_of_hasCompactSupport hk).restrict

theorem delta_normal (hv : ContDiff ℝ 1 V) (z : Space 7) (r : ℝ) :
    HasDerivAt (fun t : ℝ => height8.h (V (fill (t,z)))) (delta V 0 (fill (r,z))) r := by
  have hd : HasDerivAt (fun t : ℝ => fill (t,z)) (coord.e 0) r := by
    simp only [fill_apply,e_axis]
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (axis 0)).add_const (wall z)
  unfold delta
  rw [a_height]
  exact height8.h.hasFDerivAt.comp_hasDerivAt r
    (((hv.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt r hd)

theorem delta_wall (hv : ContDiff ℝ 1 V) (i : Fin 7) (x : P) :
    fderiv ℝ (fun y => coord.a i.succ (V (fill (x.1,y)))) x.2 (ExitProjection.axis i) =
      delta V i.succ (fill x) := by
  have hd : HasFDerivAt (fun y => fill (x.1,y)) wall x.2 := by
    simp only [fill_apply]
    exact wall.hasFDerivAt.const_add _
  have he := (coord.a i.succ).hasFDerivAt.comp x.2
    (((hv.differentiable le_rfl) _).hasFDerivAt.comp x.2 hd)
  change fderiv ℝ ((coord.a i.succ) ∘ V ∘ fun y => fill (x.1,y)) x.2 (ExitProjection.axis i) = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e_wall]
  rfl

theorem flat_divergence (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    (∫ z in above, coord.tr (fderiv ℝ V z) ∂volume) =
      ∫ y, -height8.h (V (wall y)) ∂volume := by
  let f := fun x : P => height8.h (V (fill x))
  let g := fun i : Fin 7 => fun r : ℝ => fun z : Space 7 => coord.a i.succ (V (fill (r,z)))
  have hf (y : Space 7) : Continuous (fun r : ℝ => f (r,y)) :=
    height8.h.continuous.comp (hv.continuous.comp
      (fill.continuous.comp (continuous_id.prodMk continuous_const)))
  have hg (i : Fin 7) (r : ℝ) : ContDiff ℝ 1 (g i r) :=
    (coord.a i.succ).contDiff.comp (hv.comp
      (fill.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  have hk (i : Fin 7) (r : ℝ) : HasCompactSupport (g i r) :=
    slice_compact (hc.comp_left (g:=coord.a i.succ) (map_zero _)) r
  have he (i : Fin 7) (x : P) :
      fderiv ℝ (g i x.1) x.2 (ExitProjection.axis i) = delta V i.succ (fill x) := delta_wall hv i x
  have h := half_divergence (f:=f) (df:=fun x => delta V 0 (fill x)) (g:=g) ExitProjection.axis
    (fun y => (hf y).continuousWithinAt)
    (fun y r _ => delta_normal hv y r)
    (fun y => slice_limit (hc.comp_left (g:=height8.h) (map_zero _)) y)
    (delta_integrable hv hc 0) (fun i r _ => hg i r) (fun i r _ => hk i r)
    (fun i => by simp_rw [he]; exact delta_integrable hv hc i.succ)
  have ha (x : P) : coord.tr (fderiv ℝ V (fill x)) =
      delta V 0 (fill x) + ∑ i : Fin 7, delta V i.succ (fill x) := by
    rw [Neumann.Frame.value,Fin.sum_univ_succ]
    rfl
  have hb (y) : f (0,y) = height8.h (V (wall y)) := by simp [f,fill_apply]
  simp_rw [he,hb] at h
  rw [← fill_half.integral_comp closed_fill.measurableEmbedding]
  simp_rw [ha]
  exact h

end BoundaryArea.Eight.Body
end
