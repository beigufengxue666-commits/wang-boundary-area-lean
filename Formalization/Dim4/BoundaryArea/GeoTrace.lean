import BoundaryArea.GeoAdvance

/-! 最短曲线在开段满足测地线方程，末端仅要求连续。 -/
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


structure ToWall (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun y : M => TangentSpace I y)]
    (S : E → ℝ → M) (z : E) (γ : ℝ → M) : Prop where
  start : γ =ᶠ[𝓝[≥] (0:ℝ)] S z
  cont : ContinuousOn γ (Icc 0 1)
  reg : ∀ s ∈ Ioo 0 1, RegularGeo I γ s

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem ToWall.arc (h : ToWall I S z γ) (ht : t ∈ Ioo 0 1) : Arc I S z γ t :=
  ⟨ht.1,h.start,h.cont.mono (Icc_subset_Icc_right ht.2.le),fun _ hs =>
    h.reg _ ⟨hs.1,hs.2.trans_lt ht.2⟩⟩

theorem ToWall.advance (h : ToWall I S z γ)
    (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ p, Stage I S z t p) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ p, Stage I S z t p :=
  interval_induction h₀ fun _ ht => stage_advance
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono (fun _ hs => h.arc hs))

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem RegularGeo.retime {u : ℝ} (h : RegularGeo I γ (t*u)) :
    RegularGeo I (fun s => γ (s*u)) t := by
  have hc : ContinuousAt (fun r => r*u) t := continuousAt_id.mul continuousAt_const
  refine ⟨h.1.comp (f:=fun r => r*u) hc,h.2.1,?_⟩
  intro q hq
  let φ := extChartAt I q
  let V := fun r => u • deriv (φ ∘ γ) (r*u)
  have hh : ∀ᶠ s in 𝓝 t, GeodesicAt (metricIn I q) (fun r => φ (γ (r*u))) V s :=
    (hc.eventually (h.2.2 q hq)).mono fun s hs => hs.scale
  have he : deriv (fun r => φ (γ (r*u))) =ᶠ[𝓝 t] V := hh.mono fun _ hs => hs.1.deriv
  filter_upwards [hh,eventually_eventually_nhds.mpr he] with s hs hd
  exact hs.transfer EventuallyEq.rfl hd

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] [IsManifold I 3 M] [RiemannianBundle (fun y : M => TangentSpace I y)] in
theorem normalize_segment {l : ℝ} (hl : 0 < l)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist (γ a) (γ b) = |a-b| * l) :
    UnitSegment (fun s => γ (s/l)) l := by
  have hm {s : ℝ} (hs : s ∈ Icc 0 l) : s/l ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hl.le,(div_le_one hl).mpr hs.2⟩
  intro s hs t ht
  rw [hd _ (hm hs) _ (hm ht),← sub_div,abs_div,abs_of_pos hl,div_mul_cancel₀ _ hl.ne']

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
theorem shortest_regular [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 3 E (fun y : M => TangentSpace I y)]
    {l : ℝ} (hl : 0 < l) (hu : UnitSegment (fun s => γ (s/l)) l)
    (hi : MapsTo γ (Ioo 0 1) (I.interior M)) (ht : t ∈ Ioo 0 1) :
    RegularGeo I γ t := by
  let σ := fun s => γ (s/l)
  have hm : MapsTo σ (Ioo 0 l) (I.interior M) :=
    fun _ hs => hi ⟨div_pos hs.1 hl,(div_lt_one hl).mpr hs.2⟩
  have hs : t*l ∈ Ioo 0 l := ⟨mul_pos ht.1 hl,by nlinarith [ht.2]⟩
  have hh : RegularGeo I σ (t*l) := by
    apply regular_local (V:=fun s => mfderiv 𝓘(ℝ) I σ s 1)
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s hs'
    have hk := segment_geodesic hu hs' hm
    exact ⟨hk.2.1.continuousAt,hm hs',hk.1⟩
  simpa only [σ,mul_div_cancel_right₀ _ hl.ne'] using hh.retime (u:=l) (t:=t)

end BoundaryArea.LC
