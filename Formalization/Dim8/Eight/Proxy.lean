import Eight.Setup

/-! 用两点间每个固定距离截面的最大深度给出联合可测的角度函数。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eight.Proxy
open BoundaryArea.Intrinsic

variable {M : Type*} [MetricSpace M] {p x y : M} {L r : ℝ}

theorem via (hr : r ∈ Ioo 0 L) (hl : dist p x = L)
    {α β : ℝ → M} (ha : UnitSegment α r) (h₀ : α 0 = p) (h₁ : α r = y)
    (hb : UnitSegment β (L-r)) (h₂ : β 0 = y) (h₃ : β (L-r) = x) :
    ∃ γ, UnitSegment γ L ∧ γ 0 = p ∧ γ r = y ∧ γ L = x := by
  let γ := fun s => if s ≤ r then α s else β (s-r)
  have left (s) (hs : s ≤ r) : γ s = α s := if_pos hs
  have right (s) (hs : r ≤ s) : γ s = β (s-r) := by
    rcases hs.eq_or_lt with rfl|h
    · rw [left _ le_rfl,sub_self,h₁,h₂]
    exact if_neg h.not_ge
  have hL := hr.1.le
  have hR := sub_nonneg.mpr hr.2.le
  have hs (s t : ℝ) (h : 0 ≤ s) (k : t ≤ L) (h' : s ≤ t) :
      dist (γ s) (γ t) = |s-t| := by
    rcases le_total t r with ht|ht
    · rw [left _ (h'.trans ht),left _ ht]
      exact ha s ⟨h,h'.trans ht⟩ t ⟨h.trans h',ht⟩
    rcases le_total r s with hq|hq
    · rw [right _ hq,right _ ht,hb _ ⟨sub_nonneg.mpr hq,by linarith⟩ _
        ⟨sub_nonneg.mpr ht,by linarith⟩,sub_sub_sub_cancel_right]
    have has := ha 0 ⟨le_rfl,hL⟩ s ⟨h,hq⟩
    have hay := ha s ⟨h,hq⟩ r ⟨hL,le_rfl⟩
    have hyt := hb 0 ⟨le_rfl,hR⟩ (t-r) ⟨sub_nonneg.mpr ht,by linarith⟩
    have htx := hb (t-r) ⟨sub_nonneg.mpr ht,by linarith⟩ (L-r) ⟨hR,le_rfl⟩
    rw [h₀,zero_sub,abs_neg,abs_of_nonneg h] at has
    rw [h₁,abs_of_nonpos (sub_nonpos.mpr hq)] at hay
    rw [h₂,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr ht)] at hyt
    rw [h₃,abs_of_nonpos (by linarith : t-r-(L-r) ≤ 0)] at htx
    rw [left _ hq,right _ ht,abs_of_nonpos (sub_nonpos.mpr h')]
    apply le_antisymm
    · linarith only [hay,hyt,dist_triangle (α s) y (β (t-r))]
    linarith only [hl,has,htx,dist_triangle p (α s) x,dist_triangle (α s) (β (t-r)) x]
  refine ⟨γ,?_,(left _ hL).trans h₀,(left _ le_rfl).trans h₁,(right _ hr.2.le).trans h₃⟩
  intro s h t k
  rcases le_total s t with h'|h'
  · exact hs s t h.1 k.2 h'
  rw [dist_comm,abs_sub_comm]
  exact hs t s k.1 h.2 h'

end BoundaryArea.Eight.Proxy
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eight.Proxy
open BoundaryArea.Intrinsic

variable {M : Type*} [MetricSpace M] {d : M → ℝ}

def Slice (r : ℝ) (z : M × M) :=
  {y | dist z.1 y = r ∧ dist y z.2 = dist z.1 z.2 - r}

def peak (d : M → ℝ) (r : ℝ) (z : M × M) :=
  sSup (insert 0 (d '' Slice r z))

theorem peak_unique {p x y : M} {r : ℝ} (h : Slice r (p,x) = {y}) (hd : 0 ≤ d y) :
    peak d r (p,x) = d y := by
  rw [peak,h,image_singleton,csSup_pair,max_eq_right hd]

theorem peak_meas [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hd : Continuous d) (r : ℝ) : Measurable (peak d r) := by
  have h (z : M × M) : IsCompact (insert 0 (d '' Slice r z)) := by
    have hc : IsClosed (Slice r z) :=
      (isClosed_eq (continuous_const.dist continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
    exact (hc.isCompact.image hd).insert _
  apply measurable_of_Ici
  intro a
  by_cases ha : a ≤ 0
  · have he : peak d r ⁻¹' Ici a = univ := by
      apply eq_univ_of_forall
      intro z
      exact ha.trans (le_csSup (h z).bddAbove (mem_insert _ _))
    rw [he]
    exact MeasurableSet.univ
  let S := {v : (M × M) × M | v.2 ∈ Slice r v.1 ∧ a ≤ d v.2}
  have H : IsClosed S := by
    exact ((isClosed_eq (continuous_fst.fst.dist continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.dist continuous_fst.snd)
        ((continuous_fst.fst.dist continuous_fst.snd).sub continuous_const))).inter
        (isClosed_le continuous_const (hd.comp continuous_snd))
  have he : peak d r ⁻¹' Ici a = Prod.fst '' S := by
    ext z
    constructor
    · intro hz
      change a ≤ peak d r z at hz
      have hu : peak d r z ∈ insert 0 (d '' Slice r z) :=
        (h z).sSup_mem (insert_nonempty _ _)
      rcases hu with he|⟨y,hy,he⟩
      · exact (ha (hz.trans_eq he)).elim
      exact ⟨(z,y),⟨hy,hz.trans_eq he.symm⟩,rfl⟩
    · rintro ⟨⟨z,y⟩,⟨hy,hv⟩,rfl⟩
      exact hv.trans (le_csSup (h z).bddAbove (mem_insert_of_mem _ (mem_image_of_mem _ hy)))
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ H).measurableSet

end BoundaryArea.Eight.Proxy
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eight.Proxy
open BoundaryArea.Intrinsic

variable {M : Type*} [MetricSpace M] {p x : M} {d : M → ℝ} {γ : ℝ → M} {L b : ℝ}

def angle (d : M → ℝ) (z : M × M) :=
  limsup (fun n : ℕ => peak d (1/(n+1:ℝ)) z / (1/(n+1:ℝ))) atTop

theorem meas_angle [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hd : Continuous d) : Measurable (angle d) :=
  Measurable.limsup (fun _ => (peak_meas hd _).div_const _)

theorem read_angle (hl : 0 < L) (hd : ∀ z, 0 ≤ d z) (h₀ : d (γ 0) = 0)
    (hb : HasDerivWithinAt (d ∘ γ) b (Icc 0 L) 0)
    (hs : ∀ r ∈ Ioo 0 L, Slice r (p,x) = {γ r}) : angle d (p,x) = b := by
  have hu : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show (0:ℝ) < 1/(n+1:ℝ) by positivity⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,show Icc 0 L \ {0} = Ioc 0 L by
    ext x; simp only [mem_diff,mem_Icc,mem_singleton_iff,mem_Ioc]; constructor
    · rintro ⟨⟨h,h'⟩,he⟩; exact ⟨h.lt_of_ne (Ne.symm he),h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h.le,h'⟩,h.ne'⟩,nhdsWithin_Ioc_eq_nhdsGT hl] at hb
  have he : Tendsto (fun r : ℝ => peak d r (p,x) / r) (𝓝[>] 0) (𝓝 b) := by
    apply hb.congr'
    filter_upwards [Ioo_mem_nhdsGT hl] with r hr
    rw [slope_def_field, Function.comp_apply,Function.comp_apply,h₀,sub_zero,sub_zero,
      peak_unique (hs r hr) (hd _)]
  exact (he.comp hu).limsup_eq

theorem slice_flip (hl : dist p x = L) (r : ℝ) : Slice r (x,p) = Slice (L-r) (p,x) := by
  unfold Slice
  ext y
  simp only [mem_setOf_eq,dist_comm x y,dist_comm x p,dist_comm y p,hl,sub_sub_cancel,and_comm]

end BoundaryArea.Eight.Proxy
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Eight.Proxy
open BoundaryArea.Intrinsic

variable {M : Type*} [MetricSpace M] {p x : M} {γ : ℝ → M} {L : ℝ}

theorem unique_slice
    (path : ∀ p x : M, p ≠ x → ∃ α, UnitSegment α (dist p x) ∧ α 0 = p ∧ α (dist p x) = x)
    (hl : dist p x = L) (hu : UnitSegment γ L) (h₀ : γ 0 = p) (h₁ : γ L = x)
    (un : ∀ β, UnitSegment β L → β 0 = p → β L = x → EqOn γ β (Icc 0 L))
    (r : ℝ) (hr : r ∈ Ioo 0 L) : Slice r (p,x) = {γ r} := by
  have hL := (hr.1.trans hr.2).le
  ext y
  change (dist p y = r ∧ dist y x = dist p x - r) ↔ y = γ r
  rw [hl]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨α,ha',a₁,a₂⟩ := path p y (dist_pos.mp (ha.symm ▸ hr.1))
    obtain ⟨β,hb',b₁,b₂⟩ := path y x (dist_pos.mp (hb.symm ▸ sub_pos.mpr hr.2))
    rw [ha] at ha' a₂
    rw [hb] at hb' b₂
    obtain ⟨η,hη,hp,hy,hx⟩ := via hr hl ha' a₁ a₂ hb' b₁ b₂
    exact hy.symm.trans (un η hη hp hx (Ioo_subset_Icc_self hr)).symm
  · rintro rfl
    rw [← h₀,← h₁, hu _ ⟨le_rfl,hL⟩ r (Ioo_subset_Icc_self hr),
      hu r (Ioo_subset_Icc_self hr) L ⟨hL,le_rfl⟩,zero_sub,abs_neg,abs_of_pos hr.1,
      abs_of_neg (sub_neg.mpr hr.2),neg_sub]
    exact ⟨rfl,rfl⟩

end BoundaryArea.Eight.Proxy
end
