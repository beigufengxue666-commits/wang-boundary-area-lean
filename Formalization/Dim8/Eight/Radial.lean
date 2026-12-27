import Eight.Weighted

/-! 原稿的七维边界权。完整弦长为 L，t = L/2。允许 g 在长弦区间回升。 -/
noncomputable section
namespace BoundaryArea.Eighth
open Set Filter Topology Metric MeasureTheory
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

def gs (t : ℝ) := 10/t^4 + 28/t^2 + 52 + 28*t^2 - 62*t^4
def ds (t : ℝ) := -40/t^5 - 56/t^3 + 56*t - 248*t^3
def gl (t : ℝ) := 56-288*(t-1)+972*(t-1)^2
def dl (t : ℝ) := -288+1944*(t-1)
def base (t : ℝ) := if t ≤ 1 then gs t else gl t
def dbase (t : ℝ) := if t ≤ 1 then ds t else dl t
def adj (m t : ℝ) := 31*((1-m*t^2)^2-1)
def dadj (m t : ℝ) := -124*m*t*(1-m*t^2)
def g (m t : ℝ) := base t + adj m t
def dg (m t : ℝ) := dbase t + dadj m t
def scale : ℝ := 2/625
theorem scale_pos : 0 < scale := by norm_num [scale]

theorem gs_diff {t : ℝ} (ht : 0 < t) : HasDerivAt gs (ds t) t := by
  have h := hasDerivAt_id' t
  have h₁ := (hasDerivAt_const t (10:ℝ)).div (h.pow 4) (pow_ne_zero 4 ht.ne')
  have h₂ := (hasDerivAt_const t (28:ℝ)).div (h.pow 2) (pow_ne_zero 2 ht.ne')
  convert (((h₁.add h₂).add_const 52).add ((h.pow 2).const_mul 28)).sub
    ((h.pow 4).const_mul 62) using 1
  unfold ds
  norm_num
  field_simp
  ring

theorem gl_diff (t : ℝ) : HasDerivAt gl (dl t) t := by
  have h := (hasDerivAt_id' t).sub_const 1
  convert ((h.const_mul 288).const_sub 56).add ((h.pow 2).const_mul 972) using 1
  unfold dl
  norm_num
  ring

theorem adj_diff (m t : ℝ) : HasDerivAt (adj m) (dadj m t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul m).const_sub 1
  convert ((h.pow 2).sub_const 1).const_mul 31 using 1
  unfold dadj
  norm_num
  ring

theorem base_diff {t : ℝ} (ht : 0 < t) : HasDerivAt base (dbase t) t := by
  rcases lt_trichotomy t 1 with h|rfl|h
  · rw [dbase,if_pos h.le]
    exact (gs_diff ht).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun u hu => if_pos (le_of_lt hu))
  · have H : HasDerivWithinAt base (dbase 1) (Iic 1) 1 := by
      rw [dbase,if_pos le_rfl]
      exact (gs_diff ht).hasDerivWithinAt.congr (fun u hu => if_pos hu) (if_pos le_rfl)
    have K : HasDerivWithinAt base (dbase 1) (Ici 1) 1 := by
      rw [show dbase 1 = dl 1 by norm_num [dbase,ds,dl]]
      have he : base 1 = gl 1 := by norm_num [base,gs,gl]
      apply (gl_diff _).hasDerivWithinAt.congr _ he
      intro u hu
      rcases (show 1 ≤ u from hu).eq_or_lt with rfl|hh
      · exact he
      exact if_neg hh.not_ge
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using H.union K)
  rw [dbase,if_neg h.not_ge]
  exact (gl_diff t).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun _ hu => if_neg (not_le_of_gt hu))

theorem g_diff (m : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (g m) (dg m t) t :=
  (base_diff ht).add (adj_diff m t)

theorem base_ge {t : ℝ} (ht : 0 < t) : 104/3 ≤ base t := by
  unfold base
  split_ifs with h
  · have h₂ : t^2 ≤ 1 := by nlinarith
    have h₄ : t^4 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]
    have h₅ : 10 ≤ 10 / t^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h₆ : 28 ≤ 28 / t^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    unfold gs
    linarith
  unfold gl
  linarith only [sq_nonneg (27*(t-1)-4)]

theorem g_pos (m : ℝ) {t : ℝ} (ht : 0 < t) : 0 < g m t := by
  unfold g adj
  linarith only [base_ge ht,sq_nonneg (1-m*t^2)]

def W (m L : ℝ) := if 0 < L then scale*g m (L/2) else 1
def dW (m L : ℝ) := scale*dg m (L/2)/2

@[fun_prop] theorem base_meas : Measurable base := by
  unfold base gs gl
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
@[fun_prop] theorem dbase_meas : Measurable dbase := by
  unfold dbase ds dl
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
@[fun_prop] theorem W_meas (m : ℝ) : Measurable (W m) := by
  unfold W g adj
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
@[fun_prop] theorem dW_meas (m : ℝ) : Measurable (dW m) := by
  unfold dW dg dadj
  fun_prop

theorem W_diff (m : ℝ) {L : ℝ} (h : 0 < L) : HasDerivAt (W m) (dW m L) L := by
  have H := ((g_diff m (show 0 < L/2 by positivity)).const_mul scale).comp L
    ((hasDerivAt_id' L).div_const 2)
  rw [dW,show scale*dg m (L/2)/2 = scale*dg m (L/2)*(1/2) by ring]
  exact H.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun _ hu => if_pos hu)

def cover (m t : ℝ) :=
  |scale*16*(10+28*t^2+52*t^4+28*t^6-62*t^8+adj m t*t^4)| +
  |scale*(gl t + adj m t)*(2*t)^4| +
  |scale*(56*t - 248*t^3 + dadj m t)/2| +
  |scale*(dl t + dadj m t)/2|

theorem W_cover (m : ℝ) {L : ℝ} (h : 0 < L) :
    W m L * L^4 ≤ cover m (L/2) ∧ dW m L ≤ cover m (L/2) := by
  let t := L/2
  have ht : 0 < t := half_pos h
  have he : L = 2*t := by unfold t; ring
  rw [W,if_pos h,dW,g,dg,base,dbase]
  change scale*((if t ≤ 1 then gs t else gl t)+adj m t)*L^4 ≤ cover m t ∧
    scale*((if t ≤ 1 then ds t else dl t)+dadj m t)/2 ≤ cover m t
  rw [he]
  unfold cover
  split_ifs
  · constructor
    · rw [show scale*(gs t + adj m t)*(2*t)^4 =
          scale*16*(10+28*t^2+52*t^4+28*t^6-62*t^8+adj m t*t^4) by
            unfold gs;field_simp;ring]
      exact (le_abs_self _).trans (by
        exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have hs : ds t ≤ 56*t-248*t^3 := by
      unfold ds
      have ha : 0 < 40 / t^5 := by positivity
      have hb : 0 < 56 / t^3 := by positivity
      rw [neg_div]
      linarith
    apply le_trans (b:=scale*(56*t-248*t^3+dadj m t)/2)
    · have := scale_pos;gcongr
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  constructor
  · exact (le_abs_self _).trans (((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _)))
  exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

theorem W_bound (m K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l, 0 < l → l ≤ K →
    W m l*l^4 ≤ C ∧ dW m l ≤ C := by
  have h : Continuous (cover m) := by unfold cover adj dadj dl gl; fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show 0 ≤ |K| from abs_nonneg _)) h.continuousOn
  refine ⟨cover m x,by unfold cover; positivity,?_⟩
  intro l hl hk
  have hy := hx (show l/2 ∈ Icc (0:ℝ) |K| from ⟨by positivity,by linarith [le_abs_self K]⟩)
  exact ⟨(W_cover m hl).1.trans hy,(W_cover m hl).2.trans hy⟩

def radial (m : ℝ) : Collar.Weight where
  val := W m
  slope := dW m
  bound K := (W_bound m K).choose
  pos L := by
    unfold W
    split_ifs with h
    · exact mul_pos scale_pos (g_pos m (by positivity))
    exact zero_lt_one
  meas := W_meas m
  diff := W_diff m
  nonneg K := (W_bound m K).choose_spec.1
  growth := fun {l K} hl hk => ((W_bound m K).choose_spec.2 l hl hk).1
  upper := fun {l K} hl hk => ((W_bound m K).choose_spec.2 l hl hk).2

end BoundaryArea.Eighth
end
