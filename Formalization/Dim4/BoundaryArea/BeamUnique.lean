import BoundaryArea.BeamWindow

/-! 协变 Jacobi 初值问题的单侧唯一性。只使用开段方程和初始状态的右极限。 -/
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


theorem same_from_right {A : ℝ → E →L[ℝ] E} {f k : ℝ → E}
    {L : E →L[ℝ] E} {c : E} (hA : Tendsto A (𝓝[>] a) (𝓝 L))
    (hf : Tendsto f (𝓝[>] a) (𝓝 c)) (hk : Tendsto k (𝓝[>] a) (𝓝 c))
    (h₁ : ∀ᶠ s in 𝓝[>] a, HasDerivAt f (A s (f s)) s)
    (h₂ : ∀ᶠ s in 𝓝[>] a, HasDerivAt k (A s (k s)) s) :
    f =ᶠ[𝓝[>] a] k := by
  let C : ℝ≥0 := ⟨‖L‖+1,by positivity⟩
  have hm : ∀ᶠ s in 𝓝[>] a, ‖A s‖ < (C:ℝ) :=
    hA.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖+1 by linarith))
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm.and (h₁.and h₂))
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have ht : Tendsto (fun u => dist (f u) (k u) * Real.exp (C * (s-u))) (𝓝[>] a) (𝓝 0) := by
    have hu : Tendsto (fun u => u) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
    simpa only [dist_self,zero_mul] using
      (hf.dist hk).mul (tendsto_const_nhds (x:=(C:ℝ)) |>.mul (tendsto_const_nhds (x:=s) |>.sub hu) |>.rexp)
  apply dist_le_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hs.1] with u hu
  have h (v : ℝ) (hv : v ∈ Icc u s) := H (Icc_subset_Ioo hu.1 hs.2 hv)
  refine dist_le_of_trajectories_ODE_of_mem (s:=fun _ => univ) (v:=fun v => A v)
    (fun v hv => (ContinuousLinearMap.opNorm_le_iff_lipschitz.mp
      (h v (Ico_subset_Icc_self hv)).1.le).lipschitzOnWith)
    (fun v hv => (h v hv).2.1.continuousAt.continuousWithinAt)
    (fun v hv => (h v (Ico_subset_Icc_self hv)).2.1.hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun v hv => (h v hv).2.2.continuousAt.continuousWithinAt)
    (fun v hv => (h v (Ico_subset_Icc_self hv)).2.2.hasDerivWithinAt) (fun _ _ => mem_univ _)
    le_rfl s (right_mem_Icc.mpr hu.2.le)

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a b : ℝ} {g : E → Form E} {x v Y Z W U : ℝ → E}


def jacobiBlock (A : Symbols E) (B : Three E) (v : E) : (E × E) →L[ℝ] (E × E) :=
  let π := ContinuousLinearMap.fst ℝ E E
  let ρ := ContinuousLinearMap.snd ℝ E E
  let R := ((curvatureForm A B).flip v).flip v
  (ρ - (A v).comp π).prod ((-R).comp π - (A v).comp ρ)

theorem jacobiBlock_apply (A : Symbols E) (B : Three E) (v : E) (w : E × E) :
    jacobiBlock A B v w =
      (w.2 - A v w.1,-curvatureForm A B w.1 v v - A v w.2) := rfl

theorem JacobiSystem.state (h : JacobiSystem g x v Y Z t) :
    HasDerivAt (fun s => (Y s,Z s))
      (jacobiBlock (gamma g (x t)) (fderiv ℝ (gamma g) (x t)) (v t) (Y t,Z t)) t :=
  h.1.prodMk h.2

theorem block_cont [FiniteDimensional ℝ E] :
    Continuous (fun p : (Symbols E × Three E) × E => jacobiBlock p.1.1 p.1.2 p.2) := by
  apply continuous_clm_apply.mpr
  intro w
  have hA : Continuous (fun p : (Symbols E × Three E) × E => p.1.1) := continuous_fst.fst
  have hB : Continuous (fun p : (Symbols E × Three E) × E => p.1.2) := continuous_fst.snd
  have hV : Continuous (fun p : (Symbols E × Three E) × E => p.2) := continuous_snd
  have h₁ := (((hB.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) hV).add
    ((hA.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) hV))
  have h₂ := (((hB.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV).add
    ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) ((hA.clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1))).clm_apply (𝕜:=ℝ) hV))
  simp only [jacobiBlock_apply]
  exact ((continuous_const (y:=w.2)).sub ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) (continuous_const (y:=w.1)))).prodMk
    ((h₁.sub h₂).neg.sub ((hA.clm_apply (𝕜:=ℝ) hV).clm_apply (𝕜:=ℝ) continuous_const))

def covRate (g : E → Form E) (x v Y : ℝ → E) (s : ℝ) :=
  deriv Y s + gamma g (x s) (v s) (Y s)

theorem JacobiSystem.rate_eq (h : JacobiSystem g x v Y Z t) :
    covRate g x v Y t = Z t := by
  rw [covRate,h.1.deriv,sub_add_cancel]

theorem JacobiSystem.canonical
    (H : ∃ Z, ∀ᶠ s in 𝓝 t, JacobiSystem g x v Y Z s) :
    JacobiSystem g x v Y (covRate g x v Y) t := by
  obtain ⟨Z,hZ⟩ := H
  have h := hZ.self_of_nhds
  have he : covRate g x v Y =ᶠ[𝓝 t] Z := hZ.mono fun _ hh => hh.rate_eq
  rw [JacobiSystem,h.rate_eq]
  exact ⟨h.1,h.2.congr_of_eventuallyEq he⟩

theorem JacobiSystem.right_unique [FiniteDimensional ℝ E]
    {x₀ v₀ y₀ z₀ : E} (hg : MetricAt g x₀)
    (hx : Tendsto x (𝓝[>] a) (𝓝 x₀)) (hv : Tendsto v (𝓝[>] a) (𝓝 v₀))
    (hy : Tendsto Y (𝓝[>] a) (𝓝 y₀)) (hz : Tendsto Z (𝓝[>] a) (𝓝 z₀))
    (hw : Tendsto W (𝓝[>] a) (𝓝 y₀)) (hu : Tendsto U (𝓝[>] a) (𝓝 z₀))
    (h : ∀ᶠ s in 𝓝[>] a, JacobiSystem g x v Y Z s)
    (k : ∀ᶠ s in 𝓝[>] a, JacobiSystem g x v W U s) :
    Y =ᶠ[𝓝[>] a] W := by
  have hA := hg.regular.continuousAt.tendsto.comp hx
  have hB := (hg.regular.fderiv_right (m:=0) (by simp)).continuousAt.tendsto.comp hx
  have hh := (block_cont (E:=E)).continuousAt.tendsto.comp ((hA.prodMk_nhds hB).prodMk_nhds hv)
  have he := same_from_right hh (hy.prodMk_nhds hz) (hw.prodMk_nhds hu)
    (h.mono fun _ h' => h'.state) (k.mono fun _ k' => k'.state)
  exact he.mono fun _ h' => congrArg Prod.fst h'

theorem JacobiSystem.continue_right [FiniteDimensional ℝ E] (hg : MetricAt g (x a))
    (hx : ContinuousAt x a) (hv : ContinuousAt v a)
    (h : ∀ᶠ s in 𝓝 a, JacobiSystem g x v Y Z s)
    (k : ∀ᶠ s in 𝓝 a, JacobiSystem g x v W U s)
    (he : Y =ᶠ[𝓝[<] a] W) :
    Y a = W a ∧ Y =ᶠ[𝓝[>] a] W := by
  obtain ⟨hY,hZ⟩ := h.self_of_nhds
  obtain ⟨hW,hU⟩ := k.self_of_nhds
  have he' := tendsto_nhds_unique_of_eventuallyEq
    (hY.continuousAt.continuousWithinAt (s:=Iio a))
    (hW.continuousAt.continuousWithinAt (s:=Iio a)) he
  have hl : Y =ᶠ[𝓝[≤] a] W := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp he)] with s hs hs'
    rcases (show s ≤ a from hs).eq_or_lt with rfl|h'
    · exact he'
    · exact hs' h'
  have h₀ := left_speed hl hY hW
  rw [he'] at h₀
  have h₁ : Z a = U a := sub_left_inj.mp h₀
  refine ⟨he',?_⟩
  exact JacobiSystem.right_unique hg hx.continuousWithinAt hv.continuousWithinAt
    hY.continuousAt.continuousWithinAt hZ.continuousAt.continuousWithinAt
    (by rw [he']; exact hW.continuousAt.continuousWithinAt)
    (by rw [h₁]; exact hU.continuousAt.continuousWithinAt)
    (h.filter_mono nhdsWithin_le_nhds) (k.filter_mono nhdsWithin_le_nhds)

theorem interval_forward {P : ℝ → Prop} (h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), P s)
    (h : ∀ t ∈ Ioo (0:ℝ) b, (∀ᶠ s in 𝓝[<] t, P s) → P t ∧ ∀ᶠ s in 𝓝[>] t, P s) :
    ∀ t ∈ Ioo (0:ℝ) b, P t := by
  intro t ht
  by_contra hh
  let B := {s | s ∈ Ioo 0 b ∧ ¬ P s}
  have hn : B.Nonempty := ⟨t,ht,hh⟩
  obtain ⟨r,hr,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  have hl : r ∈ lowerBounds B := fun _ hy =>
    le_of_not_gt (fun h' => hy.2 (hP ⟨hy.1.1,h'⟩))
  let a := sInf B
  have ha : a ∈ Ioo 0 b :=
    ⟨hr.trans_le (le_csInf hn hl),(csInf_le ⟨r,hl⟩ (show t ∈ B from ⟨ht,hh⟩)).trans_lt ht.2⟩
  have hL : ∀ᶠ s in 𝓝[<] a, P s := by
    filter_upwards [Ioo_mem_nhdsLT ha.1] with s hs
    by_contra h'
    exact hs.2.not_ge (csInf_le ⟨r,hl⟩ (show s ∈ B from ⟨⟨hs.1,hs.2.trans ha.2⟩,h'⟩))
  obtain ⟨he,hR⟩ := h a ha hL
  obtain ⟨q,hq,hQ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hR
  have hq' : q ∈ lowerBounds B := by
    intro s hs
    have hs' : a ≤ s := csInf_le ⟨r,hl⟩ hs
    apply le_of_not_gt
    intro h'
    exact hs.2 (hs'.eq_or_lt.elim (fun e => e ▸ he) (fun h'' => hQ ⟨h'',h'⟩))
  exact hq.not_ge (le_csInf hn hq')

theorem rate_limit [FiniteDimensional ℝ E] {x₀ v₀ w₀ : E} (hg : MetricAt g x₀)
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 x₀)) (hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 v₀))
    (h : ∃ W : ℝ → E, ContDiffAt ℝ 1 W 0 ∧ W 0 = w₀ ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), Y s = s • W s) :
    Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (covRate g x v Y) (𝓝[>] (0:ℝ)) (𝓝 w₀) := by
  obtain ⟨W,hw,h₀,he⟩ := h
  let f := fun s : ℝ => s • W s
  have hf : ContDiffAt ℝ 1 f 0 := contDiffAt_id.smul hw
  have hd : deriv f 0 = w₀ := by
    simpa only [one_smul,zero_smul,h₀,add_zero,zero_add] using
      ((hasDerivAt_id' (0:ℝ)).smul (hw.differentiableAt le_rfl).hasDerivAt).deriv
  have hc : ContinuousAt (deriv f) 0 :=
    (hf.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  have he' : ∀ᶠ s in 𝓝[>] (0:ℝ), Y =ᶠ[𝓝 s] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he))] with s hs hs'
    filter_upwards [Ioi_mem_nhds (show 0 < s from hs),hs'] with u hu hu'
    exact hu' hu
  have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' := (hf.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
    rw [show f 0 = 0 from zero_smul ℝ _] at h'
    exact h'.congr' (he.mono fun _ h' => h'.symm)
  have hd' : Tendsto (deriv Y) (𝓝[>] (0:ℝ)) (𝓝 w₀) := by
    rw [← hd]
    exact hc.continuousWithinAt.tendsto.congr' (he'.mono fun _ h' => h'.deriv_eq.symm)
  have hΓ : Continuous (fun y : (Symbols E × E) × E => y.1.1 y.1.2 y.2) :=
    (continuous_fst.fst.clm_apply (𝕜:=ℝ) continuous_fst.snd).clm_apply continuous_snd
  have h' := hΓ.continuousAt.tendsto.comp
    (((hg.regular.continuousAt.tendsto.comp hx).prodMk_nhds hv).prodMk_nhds hy)
  refine ⟨hy,?_⟩
  simpa only [map_zero,add_zero] using hd'.add h'

end BoundaryArea.LC
end
