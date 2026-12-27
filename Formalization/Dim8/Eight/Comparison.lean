import Eight.Radial
import Eight.ResPos

noncomputable section
namespace BoundaryArea.Eighth
open Set MeasureTheory
set_option maxHeartbeats 5600000
set_option maxRecDepth 12288

def drift (m t z : ℝ) :=
  (7/(2*t*z)-6-1/z^2)*g m t + (1/z-z)/2*dg m t
def spec (m t z : ℝ) := 4*t^2*(1-z^2)-7*(1-2*t^2-m)^2
def total (m t z : ℝ) := t^7*(625/2+drift m t z+31/2*spec m t z)
def center (t z : ℝ) := 2*(z-t)*xi t z/den t z
def E (t z : ℝ) := 1 + scale*(drift (center t z) t z + 31/2*spec (center t z) t z)
def F (t z : ℝ) := t^7*E t z

theorem square (m t z : ℝ) (ht : 0 < t) (hz : 0 < z) :
    z^2*(total m t z - total 0 t z) =
      31/2*t^7*(4*m*(z-t)*xi t z - m^2*den t z) := by
  unfold total drift spec g dg adj dadj xi den
  field_simp
  ring

theorem freeS {t z : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hz : 0 < z) :
    z^2*(z*anglePoly z - costS t z - 3/7*(t-z)^2 - total 0 t z) = sFree t z := by
  have hd : z^2*t^7*drift 0 t z = sMass t z := by
    unfold drift dg g base dbase
    rw [if_pos hu,if_pos hu]
    unfold gs ds adj dadj sMass
    field_simp
    ring
  unfold sFree total spec
  rw [← hd]
  ring

theorem freeL {t z : ℝ} (ht : 0 < t) (hu : 1 < t) (hz : 0 < z) :
    z^2*(z*anglePoly z - costL z - 3/7*(t-z)^2 - total 0 t z) = t^11*lFree (1/t) z := by
  have hd : z^2*t^7*drift 0 t z = t^11*lMass (1/t) z := by
    unfold drift dg g base dbase
    rw [if_neg hu.not_ge,if_neg hu.not_ge]
    unfold gl dl adj dadj lMass
    field_simp
    ring
  unfold lFree total spec
  field_simp
  linear_combination -14*hd

theorem short {t z : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (m : ℝ) :
    total m t z + costS t z + 3/7*(t-z)^2 ≤ z*anglePoly z := by
  have h₀ := ht.1
  have h₁ := hz.1
  have he : 56*den t z*z^2*(z*anglePoly z - costS t z - 3/7*(t-z)^2 - total m t z) =
      sRes t z + 868*t^7*(m*den t z - 2*(z-t)*xi t z)^2 := by
    unfold sRes
    rw [← freeS h₀ ht.2 h₁]
    linear_combination -56*den t z * square m t z h₀ h₁
  have hd := den_pos h₀ h₁
  have hn := sRes_nonneg (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hz)
  have hh : 0 ≤ z*anglePoly z - costS t z - 3/7*(t-z)^2 - total m t z :=
    nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity :
      0 ≤ sRes t z + 868*t^7*(m*den t z - 2*(z-t)*xi t z)^2)) (by positivity)
  linarith only [hh]

theorem long {t z : ℝ} (ht : 1 < t) (hz : z ∈ Ioc (0:ℝ) 1) (m : ℝ) :
    total m t z + costL z + 3/7*(t-z)^2 ≤ z*anglePoly z := by
  have h₀ : 0 < t := by linarith
  have h₁ := hz.1
  have h₂ : den t z = t^4 * denH (1/t) z := by unfold den denH;field_simp
  have h₃ : xi t z = t * xiH (1/t) z := by unfold xi xiH;field_simp
  have hx : t-z = t*(1-1/t*z) := by field_simp
  have hi : t^15*lRes (1/t) z =
      56*(z^2*(z*anglePoly z - costL z - 3/7*(t-z)^2 - total 0 t z)*den t z -
        62*t^7*(t-z)^2*(xi t z)^2) := by
    rw [freeL h₀ ht h₁,h₂,h₃,hx,lRes]
    field_simp
  have he : 56*den t z*z^2*(z*anglePoly z - costL z - 3/7*(t-z)^2 - total m t z) =
      t^15*lRes (1/t) z + 868*t^7*(m*den t z - 2*(z-t)*xi t z)^2 := by
    rw [hi]
    linear_combination -56*den t z * square m t z h₀ h₁
  have hd := den_pos h₀ h₁
  have hn := lRes_nonneg (show 1/t ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one h₀).mpr ht.le⟩) (Ioc_subset_Icc_self hz)
  have hh : 0 ≤ z*anglePoly z - costL z - 3/7*(t-z)^2 - total m t z :=
    nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity :
      0 ≤ t^15*lRes (1/t) z + 868*t^7*(m*den t z - 2*(z-t)*xi t z)^2)) (by positivity)
  linarith only [hh]

theorem maximizing {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (m : ℝ) :
    1+scale*(drift m t z+31/2*spec m t z) ≤ E t z := by
  have hd := den_pos ht hz
  let c := center t z
  have hc : c*den t z = 2*(z-t)*xi t z := div_mul_cancel₀ _ hd.ne'
  have ha : z^2*(total c t z-total m t z) = 31/2*t^7*den t z*(c-m)^2 := by
    linear_combination square c t z ht hz - square m t z ht hz -
      31*t^7*(c-m)*hc
  have hh : total m t z ≤ total c t z := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hz)
    rw [ha]
    positivity
  unfold total at hh
  have hl := le_of_mul_le_mul_left hh (pow_pos ht 7)
  change _ ≤ 1+scale*(drift c t z+31/2*spec c t z)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hl]) scale_pos.le)

theorem F_id (t z : ℝ) : F t z = scale*total (center t z) t z := by
  unfold F E total scale
  ring

theorem pair {t a b : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    F t a+F t b ≤ a*w b + b*w a ∧
      (a*w b + b*w a ≤ F t a+F t b → t = a ∧ t = b) := by
  have ha' := Ioc_subset_Icc_self ha
  have hb' := Ioc_subset_Icc_self hb
  have hg : F t a+F t b + scale*(3/7)*((t-a)^2+(t-b)^2) ≤ a*w b + b*w a := by
    rw [F_id,F_id,w,w]
    unfold scale
    rcases le_or_gt t 1 with h|h
    · linarith only [short ⟨ht,h⟩ ha (center t a),short ⟨ht,h⟩ hb (center t b),
        costS_pair t a b]
    linarith only [long h ha (center t a),long h hb (center t b),costL_pair ha' hb']
  unfold scale at hg
  constructor
  · linarith only [hg,sq_nonneg (t-a),sq_nonneg (t-b)]
  intro he
  constructor
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hg,he,sq_nonneg (t-a),sq_nonneg (t-b)]))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hg,he,sq_nonneg (t-a),sq_nonneg (t-b)]))

@[fun_prop] theorem E_meas : Measurable (Function.uncurry E) := by
  unfold Function.uncurry E drift spec center xi den g dg adj dadj
  fun_prop
end BoundaryArea.Eighth
end
