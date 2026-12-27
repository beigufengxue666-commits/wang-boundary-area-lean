import BoundaryArea.Segments
import Mathlib.Order.Zorn

/-! 距离球上的极小值给出精确分点后，以极大链构造整条等速最短线。
这里没有预设任何测地线存在性。 -/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Intrinsic
open Rigidity
variable {X : Type*} [MetricSpace X] {x y : X} {S : Set X}

def Straight (x : X) (S : Set X) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, dist u v = |dist x u - dist x v|

theorem maximal_straight (x y : X) :
    ∃ S : Set X, x ∈ S ∧ y ∈ S ∧ Maximal (Straight x) S := by
  have h : Straight x {x,y} := by
    intro u hu v hv
    rcases (show u = x ∨ u = y from hu) with hu|hu <;>
      rcases (show v = x ∨ v = y from hv) with hv|hv <;>
      rw [hu,hv] <;>
      simp [abs_of_nonneg dist_nonneg,dist_comm]
  obtain ⟨S,hs,hm⟩ := zorn_subset_nonempty {s | Straight x s} (by
    intro c hc hd _
    refine ⟨⋃₀ c,?_,fun s hs => subset_sUnion_of_mem hs⟩
    intro a ha b hb
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp ha
    obtain ⟨B,hB,hb⟩ := mem_sUnion.mp hb
    obtain ⟨D,hD,hAD,hBD⟩ := hd.directedOn A hA B hB
    exact hc hD a (hAD ha) b (hBD hb)) {x,y} h
  exact ⟨S,hs (by simp),hs (by simp),hm⟩

theorem add_to_chain (h : Maximal (Straight x) S) (z : X)
    (hz : ∀ a ∈ S, dist a z = |dist x a - dist x z|) : z ∈ S := by
  have hh : Straight x (insert z S) := by
    intro a ha b hb
    rcases mem_insert_iff.mp ha with ha|ha <;> rcases mem_insert_iff.mp hb with hb|hb
    · rw [ha,hb]
      simp
    · rw [ha,dist_comm,abs_sub_comm]
      exact hz _ hb
    · rw [hb]
      exact hz _ ha
    · exact h.prop _ ha _ hb

  exact h.2 hh (subset_insert _ _) (mem_insert _ _)

theorem closed_chain (h : Maximal (Straight x) S) : IsClosed S := by
  refine isClosed_of_closure_subset fun z hz => add_to_chain h z ?_
  intro a ha
  have hc : IsClosed {v : X | dist a v = |dist x a - dist x v|} :=
    isClosed_eq (continuous_const.dist continuous_id)
      (continuous_const.sub (continuous_const.dist continuous_id)).abs
  exact closure_minimal (fun v hv => h.prop a ha v hv) hc hz

def Divisible (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r ∈ Icc 0 (dist x y), ∃ z, dist x z = r ∧ dist z y = dist x y - r

theorem no_gap [CompactSpace X] (d : Divisible X) (h : Maximal (Straight x) S)
    (hx : x ∈ S) (hy : y ∈ S) {r : ℝ} (hr : r ∈ Icc 0 (dist x y)) :
    ∃ z ∈ S, dist x z = r := by
  have hc := closed_chain h
  have hd : Continuous (dist x) := continuous_const.dist continuous_id
  have hl := (hc.inter (isClosed_le hd (continuous_const (y:=r)))).isCompact
  have hu := (hc.inter (isClosed_le (continuous_const (y:=r)) hd)).isCompact
  obtain ⟨a,⟨ha,har⟩,hma⟩ := hl.exists_isMaxOn ⟨x,hx,by simpa using hr.1⟩ hd.continuousOn
  obtain ⟨b,⟨hb,hbr⟩,hmb⟩ := hu.exists_isMinOn ⟨y,hy,hr.2⟩ hd.continuousOn
  change dist x a ≤ r at har
  change r ≤ dist x b at hbr
  have hab := h.prop a ha b hb
  rw [abs_of_nonpos (sub_nonpos.mpr (har.trans hbr))] at hab
  obtain ⟨z,haz,hzb⟩ := d a b (r-dist x a)
    ⟨sub_nonneg.mpr har,by linarith only [hab,hbr]⟩
  have hz : dist x z = r := by
    linarith only [dist_triangle x a z,dist_triangle x z b,haz,hzb,hab]
  refine ⟨z,add_to_chain h z ?_,hz⟩
  intro w hw
  have little := abs_dist_sub_le w z x
  rw [dist_comm w x,dist_comm z x] at little
  refine le_antisymm ?_ little
  rw [hz]
  rcases le_total (dist x w) r with hw'|hw'
  · have hwa : dist x w ≤ dist x a := hma ⟨hw,hw'⟩
    have he := h.prop w hw a ha
    rw [abs_of_nonpos (sub_nonpos.mpr hwa)] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hw')]
    linarith only [he,dist_triangle w a z,haz]
  · have hbw : dist x b ≤ dist x w := hmb ⟨hw,hw'⟩
    have he := h.prop w hw b hb
    rw [abs_of_nonneg (sub_nonneg.mpr hbw)] at he
    rw [abs_of_nonneg (sub_nonneg.mpr hw')]
    linarith only [he,dist_triangle w b z,dist_comm b z,hzb,hab]

theorem Divisible.segments [CompactSpace X] (d : Divisible X) :
    Segments (univ : Set X) := by
  intro x _ y _
  obtain ⟨S,hx,hy,h⟩ := maximal_straight x y
  have hf (t : ℝ) : ∃ z ∈ S, t ∈ Icc (0:ℝ) 1 → dist x z = t * dist x y := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨z,hz,he⟩ := no_gap d h hx hy
        (r := t * dist x y) ⟨mul_nonneg ht.1 dist_nonneg,mul_le_of_le_one_left dist_nonneg ht.2⟩
      exact ⟨z,hz,fun _ => he⟩
    · exact ⟨x,hx,fun ht' => (ht ht').elim⟩
  choose c hc hd using hf
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (c s) (c t) = |s-t| * dist x y := by
    rw [h.prop _ (hc s) _ (hc t),hd s hs,hd t ht,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]
  have hl : LipschitzOnWith (nndist x y) c (Icc (0:ℝ) 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [he s hs t ht,Real.dist_eq,mul_comm]
    exact le_rfl
  refine ⟨c,?_,?_,hl.continuousOn,fun _ _ => mem_univ _,he⟩
  · exact (dist_eq_zero.mp (by simpa using hd 0 (left_mem_Icc.mpr zero_le_one) :
      dist x (c 0) = 0)).symm
  · apply dist_eq_zero.mp
    rw [h.prop _ (hc 1) _ hy,hd 1 (right_mem_Icc.mpr zero_le_one),one_mul,sub_self,abs_zero]

end BoundaryArea.Intrinsic
