import BoundaryArea.ExpSlice

/-! 局部指数映射的严格导数和局部逆，不假设正规邻域。 -/
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped ContDiff NNReal
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {x v : E} {Φ : (E × E) × ℝ → E × E}
    {U : Set (E × E)}

variable [FiniteDimensional ℝ E] {f : E → E}

theorem ExpGerm.derivative (h : ExpGerm g x f) (hg : MetricAt g x)
    (hd : DifferentiableAt ℝ f 0) : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 := by
  have he : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ E := by
    ext w
    obtain ⟨Φ,hΦ⟩ := hg.flow_one w
    have ht : Tendsto (fun t : ℝ => (w,t)) (𝓝 (0:ℝ)) (𝓝 (w,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hh : (fun t : ℝ => f (t • w)) =ᶠ[𝓝 0] track Φ x w := ht.eventually (h.agrees hΦ)
    have hv : HasDerivAt (track Φ x w) w 0 := by
      have he := hΦ.self_of_nhds.2.2.1
      change HasDerivAt (track Φ x w) (Φ ((x,w),0)).2 0 at he
      rw [hΦ.self_of_nhds.2.1] at he
      exact he
    have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const w
    have ha : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • w) := by rw [zero_smul]; exact hd.hasFDerivAt
    exact (ha.comp_hasDerivAt 0 hl).unique (hv.congr_of_eventuallyEq hh)
  exact he ▸ hd.hasFDerivAt

theorem MetricAt.exponential (hg : MetricAt g x) {n : ℕ} (hn : 1 ≤ n)
    (hs : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) g x) :
    ∃ f, ExpGerm g x f ∧ ContDiffAt ℝ n f 0 ∧
      HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0 := by
  obtain ⟨K,U,hU,hl⟩ := (hg.sprayC 0).exists_lipschitzOnWith
  obtain ⟨Φ,hΦ⟩ := geodesic_flow hn hg.pos hs 0
  have hn' : (1:WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  obtain ⟨f,hf,hc⟩ := exp_slice hn' hU hl hΦ
  exact ⟨f,hf,hc,hc.hasStrictFDerivAt' (hf.derivative hg (hc.differentiableAt hn')) hn'⟩

theorem MetricAt.normal_chart (hg : MetricAt g x) :
    ∃ e : OpenPartialHomeomorph E E, (0:E) ∈ e.source ∧ ExpGerm g x e ∧
      ContDiffAt ℝ 1 e 0 ∧ ContDiffAt ℝ 1 e.symm x ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id ℝ E) 0 := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨f,hf,hc,hd⟩ := hg.exponential (n:=1) le_rfl (by norm_num; exact hg.smooth)
  have hd' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hd.hasFDerivAt
  have hc' : ContDiffAt ℝ 1 f 0 := by simpa using hc
  let e := hc'.toOpenPartialHomeomorph f hd' le_rfl
  refine ⟨e,hc'.mem_toOpenPartialHomeomorph_source hd' le_rfl,hf,hc',?_,hd⟩
  have hi : ContDiffAt ℝ 1 e.symm (f 0) := hc'.to_localInverse hd' le_rfl
  rwa [hf.origin] at hi

end BoundaryArea.LC
