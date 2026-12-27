import Eight.Volume
import Eight.HalfDiv

/-! 八维半空间与正半轴乘七维平面的体积。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16384
open Set Filter Topology MeasureTheory
namespace BoundaryArea.Eight.Body
open LC Intrinsic Neumann Problem
local notation "E" => Space 8
local notation "P" => ℝ × Space 7

def cut : E →L[ℝ] P := height8.h.prod projectWall

def fill : P →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (Space 7)).smulRight (axis 0) +
  wall.comp (ContinuousLinearMap.snd ℝ ℝ (Space 7))

theorem fill_apply (r : ℝ) (z : Space 7) : fill (r,z) = r • axis 0 + wall z := rfl

theorem height_fill (x : P) : height8.h (fill x) = x.1 := by
  rw [show fill x = x.1 • axis 0 + wall x.2 from rfl,map_add,map_smul]
  have h : height8.h (axis 0) = 1 := by
    change axis 0 0 = 1
    simp [axis,PiLp.basisFun_apply]
  rw [h,smul_eq_mul,mul_one,show height8.h (wall x.2) = 0 from wall_zero x.2,add_zero]

theorem fill_succ (x : P) (i : Fin 7) : fill x i.succ = x.2 i := by
  change x.1 * axis 0 i.succ + x.2 i = x.2 i
  simp [axis,PiLp.basisFun_apply]

theorem cut_fill (x : P) : cut (fill x) = x := by
  apply Prod.ext
  · exact height_fill x
  ext i
  exact fill_succ x i

theorem fill_cut (x : E) : fill (cut x) = x := by
  ext i
  cases i using Fin.cases
  · exact height_fill (cut x)
  rename_i j
  exact fill_succ (cut x) j

theorem cut_preserves : MeasurePreserving cut volume volume := by
  let Q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
  let L := Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin 7 → ℝ))
  have he : (cut : E → P) = L ∘ Q ∘ WithLp.ofLp := by
    funext x
    apply Prod.ext
    · rfl
    ext i
    change x i.succ = x ((0 : Fin 8).succAbove i)
    rw [Fin.zero_succAbove]
  rw [he]
  have ht : MeasurePreserving Q volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
  have hl : MeasurePreserving L volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp _)
  exact hl.comp (ht.comp (PiLp.volume_preserving_ofLp _))

theorem fill_preserves : MeasurePreserving fill volume volume := by
  have hm : Measurable fill := fill.continuous.measurable
  refine ⟨hm,?_⟩
  conv_lhs => rw [← cut_preserves.map_eq]
  rw [Measure.map_map hm cut_preserves.measurable,show (fill ∘ cut) = id from funext fill_cut,
    Measure.map_id]

def above := {x : E | 0 < height8.h x}

theorem fill_half : MeasurePreserving fill (upHalf volume) (volume.restrict above) := by
  have hs : MeasurableSet above := isOpen_lt continuous_const height8.h.continuous |>.measurableSet
  have he : (fill ⁻¹' above) = Ioi (0:ℝ) ×ˢ (univ : Set (Space 7)) := by
    ext p
    simp [above,height_fill]
  have h := fill_preserves.restrict_preimage hs
  rw [he,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at h
  exact h

end BoundaryArea.Eight.Body
end
