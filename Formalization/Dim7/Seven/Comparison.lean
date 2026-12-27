import Seven.Series

/-! 七维短弦比较、长弦延拓和两端点的严格比较。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def J (t : ℝ) := (1-3*v)*(1+2*t)+(172-527*v)/5*t^2 +
    (2157*v-707)/10*t^3+(174-529*v)/5*t^4

theorem J_lower (ht : 0 ≤ t) (hu : t ≤ 1) :
    0.00085 + 0.031*(t-8/11)^2 ≤ J t := by
  let p : ℝ := 8/11
  let C := (174-529*v)/5
  let B := (2157*v-707)/10+2*p*C
  let A := (172-527*v)/5+2*p*B-p^2*C
  let L := 1-3*v-p^2*A
  let R := L+2*(1-3*v)+2*p*A-p^2*B
  have E : J t = (t-p)^2*(A+B*t+C*t^2)+(1-t)*L+t*R := by
    unfold J R L A B C p
    ring
  have h₁ : 0.031 ≤ A := by unfold A B C p; linarith [vb]
  have h₂ : 0 ≤ B := by unfold B C p; linarith [vb]
  have h₃ : 0 ≤ C := by unfold C; linarith [vb]
  have h₄ : 0.00085 ≤ L := by unfold L A B C p; linarith [vb]
  have h₅ : 0.00085 ≤ R := by unfold R L A B C p; linarith [vb]
  have h₆ : 0.031 ≤ A+B*t+C*t^2 :=
    le_trans h₁ (by linarith [mul_nonneg h₂ ht, mul_nonneg h₃ (sq_nonneg t)])
  rw [E]
  change 0.00085+0.031*(t-p)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₆ (sq_nonneg (t-p)),
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left h₅ ht]

theorem J_corrected (ht : t ∈ UnitI) :
    0.00085*(1-t)^2 ≤ 1-3*v-t^6+3*t^2*(2*t-1)*G t := by
  have E : 1-3*v-t^6+3*t^2*(2*t-1)*G t =
      J t*(1-t)^2+3*t^2*(2*t-1)*(G t-P3 t) := by unfold J P3; ring
  rw [E]
  have h := J_lower ht.1 ht.2
  obtain ⟨hl,hu⟩ := G_tail ht
  rcases le_total 1 (2*t) with h₁ | h₁
  · have hj : 0.00085 ≤ J t := by linarith [sq_nonneg (t-8/11)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁)) hl)
  have hj : 0.00085+1/810 ≤ J t := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-t by linarith) (show 0 ≤ 8/11+8/11-1/2-t by linarith)]
  have h₂ : t^2*(1-2*t) ≤ 1/27 := by
    linarith only [mul_nonneg (sq_nonneg (t-1/3)) (show 0 ≤ 2*t+1/3 by linarith [ht.1])]
  have h₃ : (1-t)^4 ≤ (1-t)^2 := pow_le_pow_of_le_one
    (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (by decide)
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_right h₂ hl, hu,h₃]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def F0 (t z : ℝ) := t^6 + (-5-1/z^2)*t^3*G t +
    (3*t^2*G t+t^3*G1 t)/(2*z) + z*(3*t^2*G t-t^3*G1 t)/2

def L (t z : ℝ) := t*G t + z/2*(G t-t*G1 t)+z^2*w1 t + z^3*W t z

theorem L_id (ht : t ∈ UnitI) (hz : 0 < z) :
    z^2*(z*w z-F0 t z) = (t-z)^2*L t z := by
  have h : w z = w t + (z-t)*w1 t + (z-t)^2*W t z := by
    simp only [W,rem,one_mul,add_sub_cancel]
    by_cases he : z = t
    · simp [he]
    have hh := sub_ne_zero.mpr he
    field_simp
    ring
  rw [h, L, (dom ht).w1_eq]
  unfold F0 w
  field_simp
  ring

theorem L_one (ht : t ∈ UnitI) (hu : t < 1) : 0.00085 ≤ L t 1 := by
  have H := L_id ht (show (0:ℝ)<1 by norm_num)
  rw [w_one,F0] at H
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne))
  linarith only [H,J_corrected ht]

theorem W_one (ht : t ∈ UnitI) (hu : t < 1) : W t 1 ≤ -0.013 := by
  have h : (1:ℝ) ∈ UnitI := ⟨zero_le_one,le_rfl⟩
  apply le_trans (W_anti ⟨le_rfl,zero_le_one⟩ h ht h one_ne_zero hu.ne'
    ht.1 le_rfl (.inl zero_le_one))
  norm_num [W,rem,w1_zero,w_zero,w_one]
  linarith [G0_lower,vb]

theorem L_compare (ht : t ∈ UnitI) (hu : t < 1) (hz : z ∈ UnitI) (hne : z ≠ t) :
    0.00085*z + 0.0096*z*(1-z) ≤ L t z := by
  have ha := W_anti ht hz ht ⟨zero_le_one,le_rfl⟩ hne hu.ne' le_rfl hz.2 (.inr rfl)
  have hb : w1 t + (1+z)*W t 1 ≤ -0.0096 := by
    nlinarith [w1_le ht, W_one ht hu, hz.1]
  have hc := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have hd := mul_le_mul_of_nonneg_left (L_one ht hu) hz.1
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) ht.1) (G_pos ht).le
  unfold L at *
  linarith only [mul_le_mul_of_nonneg_left ha (pow_nonneg hz.1 3),
    mul_le_mul_of_nonneg_left hb hc, hd, he]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def cost (z : ℝ) := if z ≤ 3/5 then (0.0068:ℝ) else 0

theorem one_short_lt (ht : t ∈ UnitI) (hu : t < 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    (0.0007 + cost z)*(t-z)^2 ≤ z*w z-F0 t z := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz.1)
  rw [L_id ht hz.1, ← mul_assoc, mul_comm ((t-z)^2)]
  by_cases h : z = t
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (L_compare ht hu (Ioc_subset_Icc_self hz) h)
  unfold cost
  split_ifs with h₁
  · nlinarith [hz.1]
  · nlinarith [hz.1,hz.2]

theorem one_short (ht : t ∈ UnitI) (hz : z ∈ Ioc (0:ℝ) 1) :
    (0.0007 + cost z)*(t-z)^2 ≤ z*w z-F0 t z := by
  have h : t ∈ closure (Ico (0:ℝ) 1) := by rwa [closure_Ico zero_ne_one]
  have hG := (dom ht).d0.continuousAt
  have hG1 := (dom ht).d1.continuousAt
  have h₀ : ContinuousAt (fun r : ℝ => (0.0007 + cost z)*(r-z)^2) t := by fun_prop
  have h₁ : ContinuousAt (fun r : ℝ => z*w z-F0 r z) t := by unfold F0; fun_prop
  haveI := mem_closure_iff_nhdsWithin_neBot.mp h
  exact le_of_tendsto_of_tendsto (h₀.continuousWithinAt (s:=Ico 0 1)) h₁.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Ico (0:ℝ) 1) => one_short_lt ⟨hr.1,hr.2.le⟩ hr.2 hz)

theorem cost_nn (z : ℝ) : 0 ≤ cost z := by unfold cost; split <;> norm_num

theorem pay_ordered (t : ℝ) (hx : x ∈ UnitI) (hy : y ∈ UnitI) (h : x ≤ y) :
    (y-x)*(w y-w x) ≤ cost x*(t-x)^2+cost y*(t-y)^2 := by
  rcases le_total (3/5) y with hl|hl
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (sub_nonpos.mpr (w_order hx.1 hy.2 h hl)))
        (add_nonneg (mul_nonneg (cost_nn _) (sq_nonneg _))
          (mul_nonneg (cost_nn _) (sq_nonneg _)))
  rw [cost,cost,if_pos (h.trans hl),if_pos hl]
  linarith only [mul_le_mul_of_nonneg_left (w_lip hx.1 hy.2 h) (sub_nonneg.mpr h),
    sq_nonneg (2*t-x-y)]

theorem pay (t : ℝ) (hx : x ∈ UnitI) (hy : y ∈ UnitI) :
    (y-x)*(w y-w x) ≤ cost x*(t-x)^2+cost y*(t-y)^2 := by
  rcases le_total x y with h|h
  · exact pay_ordered t hx hy h
  linarith only [pay_ordered t hy hx h]

theorem short (ht : t ∈ UnitI) (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    F0 t x + F0 t y + 0.0007*((t-x)^2+(t-y)^2) ≤ x*w y+y*w x := by
  linarith only [one_short ht hx, one_short ht hy,
    pay t (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def c₀ := 7*v-2
def long (t : ℝ) := v-c₀*(1-1/t)+0.21*(1-1/t)^2-0.07*(1-1/t)^3
def fall (t : ℝ) := (c₀-0.42*(1-1/t)+0.21*(1-1/t)^2)/t^2

theorem c₀_pos : 0 < c₀ := by unfold c₀; linarith [vb]

theorem long_deriv (ht : 0 < t) : HasDerivAt long (-fall t) t := by
  have I := (hasDerivAt_id' t).inv ht.ne'
  have H := (show HasDerivAt (fun t : ℝ => 1-1/t) _ t by
    simpa only [one_div] using I.const_sub (1:ℝ))
  convert ((((H.const_mul c₀).const_sub v).add
    ((H.pow 2).const_mul 0.21)).sub ((H.pow 3).const_mul 0.07)) using 1
  unfold fall
  norm_num
  ring

theorem long_one : long 1 = v := by norm_num [long]
theorem fall_one : fall 1 = c₀ := by norm_num [fall]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem long_P (ht : 1 < t) : 0 < t^6*fall t-c₀ := by
  have E : t^6*fall t-c₀ =
      (28*v-421/50)*(t-1)^1 +
      (42*v-261/20)*(t-1)^2 +
      (28*v-221/25)*(t-1)^3 +
      (7*v-221/100)*(t-1)^4 := by
    unfold fall c₀
    field_simp
    ring
  rw [E]
  have ht' := sub_pos.mpr ht
  have h0 : 0 < 28*v-421/50 := by linarith [vb]
  have h1 : 0 < 42*v-261/20 := by linarith [vb]
  have h2 : 0 < 28*v-221/25 := by linarith [vb]
  have h3 : 0 < 7*v-221/100 := by linarith [vb]
  positivity

theorem long_H1 (ht : 1 < t) : 0 < (6-3/t)*(t^6*long t)+(1-3*v)-t^6 := by
  have E : (6-3/t)*(t^6*long t)+(1-3*v)-t^6 =
      (2163/100-66*v)*(t-1)^2 +
      (3347/50-204*v)*(t-1)^3 +
      (8583/100-261*v)*(t-1)^4 +
      (1284/25-156*v)*(t-1)^5 +
      (296/25-36*v)*(t-1)^6 := by
    unfold long c₀
    field_simp
    ring
  rw [E]
  have ht' := sub_pos.mpr ht
  have h0 : 0 < 2163/100-66*v := by linarith [vb]
  have h1 : 0 < 3347/50-204*v := by linarith [vb]
  have h2 : 0 < 8583/100-261*v := by linarith [vb]
  have h3 : 0 < 1284/25-156*v := by linarith [vb]
  have h4 : 0 < 296/25-36*v := by linarith [vb]
  positivity

theorem long_H2 (ht : 1 < t) : 0 < v-c₀+(2-3/t)*(t^6*long t)+t^6*fall t := by
  have E : v-c₀+(2-3/t)*(t^6*long t)+t^6*fall t =
      (32*v-521/50)*(t-1)^1 +
      (56*v-863/50)*(t-1)^2 +
      (24*v-249/50)*(t-1)^3 +
      (721/50-34*v)*(t-1)^4 +
      (371/25-40*v)*(t-1)^5 +
      (107/25-12*v)*(t-1)^6 := by
    unfold long fall c₀
    field_simp
    ring
  rw [E]
  have ht' := sub_pos.mpr ht
  have h0 : 0 < 32*v-521/50 := by linarith [vb]
  have h1 : 0 < 56*v-863/50 := by linarith [vb]
  have h2 : 0 < 24*v-249/50 := by linarith [vb]
  have h3 : 0 < 721/50-34*v := by linarith [vb]
  have h4 : 0 < 371/25-40*v := by linarith [vb]
  have h5 : 0 < 107/25-12*v := by linarith [vb]
  positivity

theorem long_H3 (ht : 1 < t) : 0 < t^6*long t-v-(t^6*fall t-c₀)/2 := by
  have E : t^6*long t-v-(t^6*fall t-c₀)/2 =
      (621/100-15*v)*(t-1)^1 +
      (3347/200-41*v)*(t-1)^2 +
      (2519/100-64*v)*(t-1)^3 +
      (4431/200-117*v/2)*(t-1)^4 +
      (1063/100-29*v)*(t-1)^5 +
      (107/50-6*v)*(t-1)^6 := by
    unfold long fall c₀
    field_simp
    ring
  rw [E]
  have ht' := sub_pos.mpr ht
  have h0 : 0 < 621/100-15*v := by linarith [vb]
  have h1 : 0 < 3347/200-41*v := by linarith [vb]
  have h2 : 0 < 2519/100-64*v := by linarith [vb]
  have h3 : 0 < 4431/200-117*v/2 := by linarith [vb]
  have h4 : 0 < 1063/100-29*v := by linarith [vb]
  have h5 : 0 < 107/50-6*v := by linarith [vb]
  positivity

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def g (t : ℝ) := if t ≤ 1 then G t / t^3 else long t
def dg (t : ℝ) := if t ≤ 1 then (t*G1 t-3*G t)/t^4 else -fall t

theorem g_short (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (fun t => G t / t^3) ((t*G1 t-3*G t)/t^4) t := by
  have hp := ht.1
  convert (dom (Ioc_subset_Icc_self ht)).d0.div ((hasDerivAt_id' t).pow 3)
    (by exact pow_ne_zero 3 hp.ne') using 1
  norm_num
  field_simp


end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem g_one : g 1 = v := by simp [g,G_one]
theorem dg_one : dg 1 = -c₀ := by norm_num [dg,G_one,G1_one,c₀]; ring

theorem g_diff (ht : 0 < t) : HasDerivAt g (dg t) t := by
  rcases lt_trichotomy t 1 with h|rfl|h
  · rw [dg, if_pos h.le]
    exact (g_short ⟨ht,h.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun u hu => if_pos (le_of_lt hu))
  · have H : HasDerivWithinAt g (dg 1) (Iic 1) 1 := by
      rw [dg,if_pos le_rfl]
      exact (g_short ⟨ht,le_rfl⟩).hasDerivWithinAt.congr
        (fun u hu => if_pos hu) (if_pos le_rfl)
    have K : HasDerivWithinAt g (dg 1) (Ici 1) 1 := by
      rw [dg_one,← fall_one]
      have he : g 1 = long 1 := g_one.trans long_one.symm
      apply (long_deriv ht).hasDerivWithinAt.congr _ he
      intro u hu
      rcases (show 1 ≤ u from hu).eq_or_lt with rfl|hh
      · exact he
      exact if_neg hh.not_ge
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using H.union K)
  rw [dg,if_neg h.not_ge]
  exact (long_deriv ht).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun u hu => if_neg (not_le.mpr hu))

theorem dg_neg (ht : 0 < t) : dg t < 0 := by
  unfold dg
  split_ifs with hu
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (sub_pos.mp (G_radial ⟨ht.le,hu⟩))) (by positivity)
  have hf := long_P (lt_of_not_ge hu)
  exact neg_neg_of_pos (pos_of_mul_pos_right (by linarith [c₀_pos] : 0 < t^6*fall t)
    (by positivity))

theorem g_pos (ht : 0 < t) : 0 < g t := by
  unfold g
  split_ifs with hu
  · exact div_pos (G_pos ⟨ht.le,hu⟩) (by positivity)
  have he := lt_of_not_ge hu
  exact pos_of_mul_pos_right
    (by linarith [long_H3 he,long_P he,vb] : 0 < t^6*long t) (by positivity)

theorem g_anti : AntitoneOn g (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ hx => (g_diff hx).continuousAt.continuousWithinAt)
    (fun _ hx => (g_diff (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (dg_neg (interior_subset hx)).le)

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def E (t z : ℝ) := 1 + g t * (3/(t*z)-5-1/z^2) + dg t/2 * (1/z-z)
def F (t z : ℝ) := t^6*E t z

theorem F_short (ht : t ∈ Ioc (0:ℝ) 1) (hz : 0 < z) : F t z = F0 t z := by
  have hp := ht.1
  rw [F,E,g,dg, if_pos ht.2,if_pos ht.2,F0]
  field_simp
  ring

theorem F_long (ht : 1 < t) (hz : z ∈ Ioc (0:ℝ) 1) : F t z < F 1 z := by
  let D := 1/z-1
  have hp := hz.1
  have hd : 0 ≤ D := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith [hz.2]))
  have he : F 1 z - F t z =
      ((6-3/t)*(t^6*long t)+(1-3*v)-t^6) +
      (v-c₀+(2-3/t)*(t^6*long t)+t^6*fall t)*D +
      (t^6*long t-v-z*(t^6*fall t-c₀)/2)*D^2 := by
    unfold F E D
    rw [g_one,dg_one,g,dg,if_neg ht.not_ge,if_neg ht.not_ge]
    field_simp
    ring
  have hq : 0 < t^6*long t-v-z*(t^6*fall t-c₀)/2 := by
    linarith only [long_H3 ht, mul_le_mul_of_nonneg_right hz.2 (long_P ht).le]
  rw [← sub_pos, he]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (long_H1 ht)
    (mul_nonneg (long_H2 ht).le hd)) (mul_nonneg hq.le (sq_nonneg _))

theorem pair (ht : 0 < t) (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    F t x+F t y ≤ x*w y + y*w x ∧
    (x*w y + y*w x ≤ F t x+F t y → t = x ∧ t = y) := by
  by_cases hu : t ≤ 1
  · rw [F_short ⟨ht,hu⟩ hx.1,F_short ⟨ht,hu⟩ hy.1]
    have h := short ⟨ht.le,hu⟩ hx hy
    constructor
    · linarith only [h,sq_nonneg (t-x),sq_nonneg (t-y)]
    intro he
    constructor
    · apply sub_eq_zero.mp
      exact sq_eq_zero_iff.mp (by linarith only [sq_nonneg (t-x),sq_nonneg (t-y),he,h])
    · apply sub_eq_zero.mp
      exact sq_eq_zero_iff.mp (by linarith only [sq_nonneg (t-x),sq_nonneg (t-y),he,h])
  have ha := lt_of_not_ge hu
  have h₁ := F_long ha hx
  have h₂ := F_long ha hy
  rw [F_short ⟨zero_lt_one,le_rfl⟩ hx.1] at h₁
  rw [F_short ⟨zero_lt_one,le_rfl⟩ hy.1] at h₂
  have h := short ⟨zero_le_one,le_rfl⟩ hx hy
  have he : F t x + F t y < x*w y + y*w x := by
    linarith only [h,h₁,h₂,sq_nonneg (1-x),sq_nonneg (1-y)]
  exact ⟨he.le, fun h' => (he.not_ge h').elim⟩

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

theorem g_bound {K : ℝ} (ht : 0 < t) (hut : t ≤ K) : g t * t^3 ≤ 1 + K^3 := by
  have hk : 0 < K := ht.trans_le hut
  rcases le_total t 1 with h|h
  · rw [g,if_pos h,div_mul_cancel₀ _ (by positivity)]
    have H := (G_tail ⟨ht.le,h⟩).2
    unfold P3 at H
    have hs := sub_nonneg.mpr h
    have hu : 1-t ≤ 1 := by linarith
    have h₀ := mul_nonpos_of_nonpos_of_nonneg (show 4*v-2 ≤ 0 by linarith [vb]) hs
    have h₁ := mul_le_mul (show (19*v-5)/2 ≤ 0.62 by linarith [vb]) (pow_le_one₀ hs hu (n:=2))
      (sq_nonneg _) (by norm_num)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg
      (show (529*v-179)/30 ≤ 0 by linarith [vb]) (pow_nonneg hs 3)
    linarith [pow_le_one₀ hs hu (n:=4),pow_nonneg hk.le 3,vb]
  · have ha := g_anti (a:=1) (b:=t) (show (0:ℝ) < 1 by norm_num) ht h
    rw [g_one] at ha
    have hb : g t ≤ 1 := by linarith [vb]
    apply le_trans (mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le 3))
    rw [one_mul]
    exact (pow_le_pow_left₀ ht.le hut 3).trans (le_add_of_nonneg_left zero_le_one)

theorem E_upper {K : ℝ} (ht : 0 < t) (hz : z ∈ Ioc (0:ℝ) 1)
    (hk : 0 < K) (hb : t ≤ K*z) :
    E t z ≤ 1 + (3*(1+K^3)*K^2)*(z/t^6) := by
  have hp := hz.1
  have h := g_bound ht (hb.trans (by nlinarith [hz.2] : K*z ≤ K))
  have ha : 0 ≤ 1/z-z := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by nlinarith [hz.2]))
  have hu : g t * (3/(t*z)) ≤ (3*(1+K^3)*K^2)*(z/t^6) := by
    field_simp
    linarith only [mul_le_mul h (pow_le_pow_left₀ ht.le hb 2) (sq_nonneg _) (by positivity)]
  unfold E
  have He := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (dg_neg ht).le (by norm_num : (0:ℝ) ≤ 2)) ha
  linarith only [hu,He,mul_le_mul_of_nonneg_left
    (show 3/(t*z)-5-1/z^2 ≤ 3/(t*z) by linarith [show 0 < 1/z^2 by positivity])
    (g_pos ht).le]


end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

@[fun_prop] theorem ser_meas (c : ℕ → ℝ) : Measurable (ser c) := by
  classical
  let p := fun (k : Finset ℕ) (t : ℝ) => ∑ i ∈ k, c i*t^i
  have hp (k) : Measurable (p k) := by unfold p; fun_prop
  let S := {t | Summable (fun i : ℕ => c i*t^i)}
  have hs : MeasurableSet S := measurableSet_exists_tendsto (l:=atTop) hp
  have h : ser c = S.indicator (fun t => liminf (fun k => p (Finset.range k) t) atTop) := by
    ext t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      exact (Tendsto.liminf_eq (show Tendsto (fun k => p (Finset.range k) t) atTop (𝓝 (ser c t))
        from (show Summable (fun i : ℕ => c i*t^i) from ht).tendsto_sum_tsum_nat)).symm
    rw [indicator_of_notMem ht]
    exact tsum_eq_zero_of_not_summable ht
  rw [h]
  exact (Measurable.liminf (fun i => hp (Finset.range i))).indicator hs

@[fun_prop] theorem w_meas : Measurable w := by unfold w G G1; fun_prop

@[fun_prop] theorem g_meas : Measurable g := by
  unfold g G long
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_ <;> fun_prop

@[fun_prop] theorem dg_meas : Measurable dg := by
  unfold dg G G1 fall
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_ <;> fun_prop

end BoundaryArea.Odd
end
