import BoundaryArea.ChordBending

/-! 把连续的六组系数送入能量函数，构造满足积分求导条件的密度。 -/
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

open Radial

theorem make_density {F : ℝ × E → ℝ} {Z : ℝ → E} {a b : ℝ}
    (hf : ContDiff ℝ 2 F) (hab : a ≤ b) (hz : ContinuousOn Z (Icc a b)) :
    ∃ d : Density, ∀ s ∈ Icc a b, ∀ r, d.value r s = F (r,Z s) := by
  let p := fun s => max a (min s b)
  let W := Z ∘ p
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hw : Continuous W := hz.comp_continuous hp
    (fun _ => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩)
  let u : ℝ × E := (1,0)
  let G := fun z => fderiv ℝ F z u
  let H := fun z => fderiv ℝ G z u
  have hg : ContDiff ℝ 1 G := (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hh : Continuous H := (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd (r s : ℝ) : HasDerivAt (fun q => (q,W s)) u r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r (W s))
  refine ⟨⟨fun r s => F (r,W s),fun r s => G (r,W s),fun r s => H (r,W s),
    fun r => hf.continuous.comp (continuous_const.prodMk hw),
    hg.continuous.comp (continuous_fst.prodMk (hw.comp continuous_snd)),
    hh.comp (continuous_fst.prodMk (hw.comp continuous_snd)),?_,?_⟩,?_⟩
  · exact fun r s => (hf.differentiable (by norm_num) (r,W s)).hasFDerivAt.comp_hasDerivAt r (hd r s)
  · exact fun r s => (hg.differentiable le_rfl (r,W s)).hasFDerivAt.comp_hasDerivAt (l:=G) r (hd r s)
  · intro s hs r
    change F (r,Z (p s)) = _
    rw [show p s = s by simp only [p,min_eq_left hs.2,max_eq_right hs.1]]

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → Form E} {x : E}

theorem smooth_patch (h : MetricAt g x) :
    ∃ G : E → Form E, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp (h.smooth.eventually (by simp))
  let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := fun s => x + χ s • (s-x)
  have hp : ContDiff ℝ 2 φ := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hm (s : E) : φ s ∈ ball x r := by
    by_cases hh : dist s x < r
    · rw [mem_ball,dist_eq_norm]
      simp only [φ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) (dist_eq_norm s x ▸ hh)
    · have hz : χ s = 0 := χ.zero_of_le_dist (le_of_not_gt hh)
      simpa only [φ,hz,zero_smul,add_zero] using (mem_ball_self (x:=x) hr)
  refine ⟨g ∘ φ,contDiff_iff_contDiffAt.mpr fun s => (hb _ (hm s)).comp s hp.contDiffAt,?_⟩
  filter_upwards [χ.eventuallyEq_one] with s hs
  change χ s = 1 at hs
  simp only [Function.comp_apply,φ,hs,one_smul,add_sub_cancel]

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

open Radial
abbrev BendData (E : Type*) := E × E × E × E × E × E

def bendData (g : E → Form E) (x v y w : E) : BendData E :=
  (x,y,bendA g x y,v,w,bendB g x v y w)

def actionValue (G : E → Form E) (p : ℝ × BendData E) : ℝ :=
  let X := parab p.2.1 p.2.2.1 p.2.2.2.1 p.1
  let V := parab p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 p.1
  (1 + G X V V)/2

theorem action_smooth (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (actionValue g) := by
  unfold actionValue parab
  fun_prop

theorem bendData_cont [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P]
    {c v y w : P → E} {s : P} {S : Set P} (hg : MetricAt g (c s))
    (hc : ContinuousWithinAt c S s) (hv : ContinuousWithinAt v S s)
    (hy : ContinuousWithinAt y S s) (hw : ContinuousWithinAt w S s) :
    ContinuousWithinAt (fun t => bendData g (c t) (v t) (y t) (w t)) S s := by
  have ha := hg.regular.continuousAt.comp_continuousWithinAt hc
  have hb := (hg.regular.fderiv_right (m:=0) (by norm_num)).continuousAt.comp_continuousWithinAt hc
  have hA := ((ha.clm_apply hy).clm_apply hy).neg
  have hB := (((((hb.clm_apply hv).clm_apply hy).clm_apply hy).add
    ((ha.clm_apply hw).clm_apply hy)).add ((ha.clm_apply hy).clm_apply hw)).neg
  exact hc.prodMk (hy.prodMk (hA.prodMk (hv.prodMk (hw.prodMk hB))))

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

open Radial

theorem density_deriv₂ (d : Density) (t : ℝ) {f : ℝ → ℝ} {z : ℝ}
    (he : (fun a => d.value a t) =ᶠ[𝓝 0] f)
    (hz : HasDerivAt (deriv f) z 0) : d.second 0 t = z := by
  have h : (fun a => d.first a t) =ᶠ[𝓝 0] deriv f := by
    filter_upwards [he.eventuallyEq_nhds] with a ha
    rw [← ha.deriv_eq,(d.d₁ a t).deriv]
  exact (d.d₂ 0 t).unique (hz.congr_of_eventuallyEq h)

end BoundaryArea.LC
end
