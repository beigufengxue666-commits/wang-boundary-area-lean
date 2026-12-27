import Five.Series

/-! 五维双端点比较。短弦的角权交换保留严格平方余项，长弦延拓使用 1/t 的一次式。 -/

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

variable {t z x y : ℝ}

def F0 (t z : ℝ) := t^4 + (-3-1/z^2)*t^3*G t +
    (3*t^2*G t+t^3*G1 t)/(2*z) + z*(t^2*G t-t^3*G1 t)/2

def L (t z : ℝ) := t*G t + z/2*(G t-t*G1 t)+z^2*w1 t + z^3*W t z

theorem L_id (ht : t ∈ UnitI) (hz : 0 < z) :
    z^2*(z*w z-F0 t z) = (t-z)^2*L t z := by
  have h : w z = w t + (z-t)*w1 t + (z-t)^2*W t z := by
    unfold W
    by_cases he : z = t
    · simp [he]
    have hh := sub_ne_zero.mpr he
    field_simp
    ring
  rw [h, L, (dom ht).w1_eq]
  unfold F0 w
  field_simp
  ring

theorem L_lower (ht : t ∈ UnitI) (hz : z ∈ UnitI) : 0.078*z^2 ≤ L t z := by
  have h₁ := mul_le_mul_of_nonneg_left (G_lb ht) ht.1
  have h₂ := mul_le_mul_of_nonneg_left (G1_ub ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (show 0.21-0.271*t ≤ G t-t*G1 t by
    linarith only [h₂,G_lb ht]) hz.1
  have h₄ := mul_le_mul_of_nonneg_left (w1_lb ht) (sq_nonneg z)
  have h₅ := mul_le_mul_of_nonneg_left (W_lower ht hz) (pow_nonneg hz.1 3)
  have h₆ := pow_le_of_le_one hz.1 hz.2 (by decide : 2 ≠ 0)
  have h₇ := pow_le_of_le_one hz.1 hz.2 (by decide : 3 ≠ 0)
  unfold L
  linarith only [h₁,h₃,h₄,h₅,h₆,h₇,ht.1,mul_le_mul_of_nonneg_left hz.2 ht.1,
    mul_le_mul_of_nonneg_left (h₆.trans hz.2) ht.1]

theorem one_short (ht : t ∈ UnitI) (hz : z ∈ Ioc (0:ℝ) 1) :
    F0 t z + 0.078*(t-z)^2 ≤ z*w z := by
  apply le_of_mul_le_mul_left _ (pow_pos hz.1 2)
  linarith only [L_id ht hz.1,
    mul_le_mul_of_nonneg_left (L_lower ht (Ioc_subset_Icc_self hz)) (sq_nonneg (t-z))]

theorem exchange (hx : x ∈ UnitI) (hy : y ∈ UnitI) (h : x ≤ y) :
    (y-x)*(w y-w x) ≤ 0.03*(y-x)^2 := by
  rcases h.eq_or_lt with e|h
  · simp [e]
  obtain ⟨r,hr,he⟩ := mv (d:=w1) (f:=w) (fun _ h => (dom h).dw) hx.1 hy.2 h
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right (w1_le
    ⟨hx.1.trans hr.1.le,hr.2.le.trans hy.2⟩) (sq_nonneg (y-x))]

theorem short (ht : t ∈ UnitI) (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    F0 t x + F0 t y + 0.018*((t-x)^2+(t-y)^2) ≤ x*w y+y*w x := by
  have hx' := Ioc_subset_Icc_self hx
  have hy' := Ioc_subset_Icc_self hy
  rcases le_total x y with h|h
  · linarith only [one_short ht hx,one_short ht hy,exchange hx' hy' h,sq_nonneg (2*t-x-y)]
  linarith only [one_short ht hx,one_short ht hy,exchange hy' hx' h,sq_nonneg (2*t-x-y)]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

variable {t : ℝ}
def c₀ := 5*v-2
def long (t : ℝ) := v-c₀*(1-1/t)
def fall (t : ℝ) := c₀/t^2

theorem c₀_pos : 0 < c₀ := by unfold c₀; linarith [vb]

theorem long_deriv (ht : 0 < t) : HasDerivAt long (-fall t) t := by
  have I := (hasDerivAt_id' t).inv ht.ne'
  have H := (show HasDerivAt (fun t : ℝ => 1-1/t) _ t by
    simpa only [one_div] using I.const_sub (1:ℝ))
  convert ((H.const_mul c₀).const_sub v) using 1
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

theorem long_P (ht : 1 < t) : 0 < t^4*fall t-c₀ := by
  rw [show t^4*fall t-c₀ = c₀*(t^2-1) by unfold fall; field_simp]
  exact mul_pos c₀_pos (by nlinarith)

theorem long_H1 (ht : 1 < t) : 0 < (4-2/t)*(t^4*long t)+(1-2*v)-t^4 := by
  have E : (4-2/t)*(t^4*long t)+(1-2*v)-t^4 =
      (10-22*v)*(t-1)^2 + (16-36*v)*(t-1)^3 + (7-16*v)*(t-1)^4 := by
    unfold long c₀
    field_simp
    ring
  rw [E]
  have h := sub_pos.mpr ht
  have h₀ : 0 < 10-22*v := by linarith [vb]
  have h₁ : 0 < 16-36*v := by linarith [vb]
  have h₂ : 0 < 7-16*v := by linarith [vb]
  positivity

theorem long_H3 (ht : 1 < t) : 0 < t^4*long t-v-(t^4*fall t-c₀)/2 := by
  have E : t^4*long t-v-(t^4*fall t-c₀)/2 =
      (v-c₀)*(t^4-1)+c₀*(t-1)*(2*t^2+t+1)/2 := by
    unfold long fall
    field_simp
    ring
  rw [E]
  have h := sub_pos.mpr ht
  have h₀ : 0 < v-c₀ := by unfold c₀; linarith [vb]
  have h₁ := c₀_pos
  have h₂ : 0 < t^4-1 := by nlinarith [show 1 < t^2 by nlinarith]
  positivity

theorem long_H2 (ht : 1 < t) : 0 < -c₀+(2-2/t)*(t^4*long t)+t^4*fall t := by
  have h₀ := long_P ht
  have h₁ : 0 < t^4*long t := by linarith [long_H3 ht,vb]
  have h₂ : 0 < 2-2/t := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < t)).mpr (by linarith))
  linarith only [h₀,mul_pos h₂ h₁]

end BoundaryArea.Odd
end

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Odd

def g (t : ℝ) := if t ≤ 1 then G t / t else long t
def dg (t : ℝ) := if t ≤ 1 then (t*G1 t-G t)/t^2 else -fall t

theorem g_short (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (fun t => G t / t) ((t*G1 t-G t)/t^2) t := by
  have hp := ht.1
  convert (dom (Ioc_subset_Icc_self ht)).d0.div (hasDerivAt_id' t) hp.ne' using 1
  ring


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
  exact neg_neg_of_pos (pos_of_mul_pos_right (by linarith [c₀_pos] : 0 < t^4*fall t)
    (by positivity))

theorem g_pos (ht : 0 < t) : 0 < g t := by
  unfold g
  split_ifs with hu
  · exact div_pos (G_pos ⟨ht.le,hu⟩) (by positivity)
  have he := lt_of_not_ge hu
  exact pos_of_mul_pos_right
    (by linarith [long_H3 he,long_P he,vb] : 0 < t^4*long t) (by positivity)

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

def E (t z : ℝ) := 1 + g t * (2/(t*z)-3-1/z^2) + dg t/2 * (1/z-z)
def F (t z : ℝ) := t^4*E t z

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
      ((4-2/t)*(t^4*long t)+(1-2*v)-t^4) +
      (-c₀+(2-2/t)*(t^4*long t)+t^4*fall t)*D +
      (t^4*long t-v-z*(t^4*fall t-c₀)/2)*D^2 := by
    unfold F E D
    rw [g_one,dg_one,g,dg,if_neg ht.not_ge,if_neg ht.not_ge]
    field_simp
    ring
  have hq : 0 < t^4*long t-v-z*(t^4*fall t-c₀)/2 := by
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

theorem g_bound {K : ℝ} (ht : 0 < t) (hut : t ≤ K) : g t * t ≤ 1 + K := by
  have hk : 0 < K := ht.trans_le hut
  rcases le_total t 1 with h|h
  · rw [g,if_pos h,div_mul_cancel₀ _ ht.ne']
    linarith [G_ub ⟨ht.le,h⟩,vb]
  · have ha := g_anti (a:=1) (b:=t) (show (0:ℝ) < 1 by norm_num) ht h
    rw [g_one] at ha
    have hb : g t ≤ 1 := by linarith [vb]
    linarith only [mul_le_mul_of_nonneg_right hb ht.le,hut]

theorem E_upper {K : ℝ} (ht : 0 < t) (hz : z ∈ Ioc (0:ℝ) 1)
    (hk : 0 < K) (hb : t ≤ K*z) :
    E t z ≤ 1 + (2*(1+K)*K^2)*(z/t^4) := by
  have hp := hz.1
  have h := g_bound ht (hb.trans (by nlinarith [hz.2] : K*z ≤ K))
  have ha : 0 ≤ 1/z-z := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by nlinarith [hz.2]))
  have hu : g t * (2/(t*z)) ≤ (2*(1+K)*K^2)*(z/t^4) := by
    field_simp
    linarith only [mul_le_mul h (pow_le_pow_left₀ ht.le hb 2) (sq_nonneg _) (by positivity)]
  unfold E
  have He := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (dg_neg ht).le (by norm_num : (0:ℝ) ≤ 2)) ha
  linarith only [hu,He,mul_le_mul_of_nonneg_left
    (show 2/(t*z)-3-1/z^2 ≤ 2/(t*z) by linarith [show 0 < 1/z^2 by positivity])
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
