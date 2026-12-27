import BoundaryArea.GeoWindow

/-! 在任意内点的一个统一时间区间上推进测地线族。 -/
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    {γ η : ℝ → M} {t a b : ℝ} {q : M}

variable {S : E → ℝ → M} {z : E} {p : M}
variable [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]


theorem stage_advance (hγ : ∀ᶠ s in 𝓝 t, Arc I S z γ s) :
    ∀ᶠ a in 𝓝[<] t, (∃ p, Stage I S z a p) → ∀ᶠ b in 𝓝 t, ∃ p, Stage I S z b p := by
  let q := γ t
  let φ := extChartAt I q
  have hm : γ t ∈ φ.source := mem_extChartAt_source q
  have h := hγ.self_of_nhds
  have hr := h.smooth _ ⟨h.pos,le_rfl⟩
  let X := recordAt I q γ t
  have hg : MetricAt (metricIn I q) X.1 := interiorMetric I hr.2.1
  obtain ⟨δ,hδ,hb⟩ := restart_window (z:=z) hg
    (isOpen_interior.mem_nhds (chart_open_at hm hr.2.1))
  have hd : ∀ᶠ a in 𝓝 t, dist (recordAt I q γ a) X < δ :=
    (hr.record hm).preimage_mem_nhds (ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show t-δ < t by linarith)),hγ.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds
      (hr.1.preimage_mem_nhds (extChartAt_source_mem_nhds' hm))] with a ha ht h₁ h₂ h₃
  rintro ⟨p,hp⟩
  obtain ⟨P,hP,_,he,hw⟩ := (hp.switch h₁ h₃).obtain_data h₁
  rw [he] at h₂
  filter_upwards [Ioi_mem_nhds (show a < t from ha),
    Iio_mem_nhds (show t < a+δ by linarith [show t-δ < a from ht])] with b hab hba
  have hab' := (show a < b from hab).le
  obtain ⟨Y,hY⟩ := hb a b hab' (by linarith [show b < a+δ from hba]) P hP h₂
  have hf := (hY.self_of_nhds.2 b (right_mem_Icc.mpr hab')).1
  refine ⟨q,fun w => Y (w,b),hf.comp z (contDiffAt_id.prodMk contDiffAt_const),?_⟩
  filter_upwards [hw,hY] with w h₄ h₅
  obtain ⟨η,hη,hq,hk⟩ := h₄
  exact hη.splice (x:=fun s => (Y (w,s)).1) (v:=fun s => (Y (w,s)).2) hq
    (fun _ _ => rfl) (hk.trans h₅.1.symm) hab'
    (fun s hs => (h₅.2 s hs).2.2) (fun s hs => (h₅.2 s hs).2.1)

theorem interval_induction {P : ℝ → Prop} (h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), P s)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ a in 𝓝[<] t, P a → ∀ᶠ b in 𝓝 t, P b) :
    ∀ t ∈ Ioo (0:ℝ) 1, P t := by
  intro b hb
  by_contra h
  let B := {s | s ∈ Ioo (0:ℝ) 1 ∧ ¬ P s}
  have hn : B.Nonempty := ⟨b,hb,h⟩
  obtain ⟨r,hr,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  have hl : r ∈ lowerBounds B := by
    intro y hy
    exact le_of_not_gt (fun hh => hy.2 (hP ⟨hy.1.1,hh⟩))
  let t := sInf B
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨hr.trans_le (le_csInf hn hl),(csInf_le ⟨r,hl⟩ (show b ∈ B from ⟨hb,h⟩)).trans_lt hb.2⟩
  obtain ⟨a,ha,ha'⟩ := ((hs t ht).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1))).exists
  have hpa : P a := by
    by_contra hx
    exact ha'.2.not_ge (csInf_le ⟨r,hl⟩ (show a ∈ B from ⟨⟨ha'.1,ha'.2.trans ht.2⟩,hx⟩))
  have hc : t ∈ closure B := csInf_mem_closure hn ⟨r,hl⟩
  obtain ⟨u,hu,hb'⟩ := (mem_closure_iff_nhds.mp hc) _ (ha hpa)
  exact hb'.2 hu

end BoundaryArea.LC
