import Eight.Setup

/-! 由加权内侧等距面比较得到每个极点的积分不等式。 -/

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

-- W is a function of the full chord length. Only an upper derivative bound
-- is needed, so increasing long-chord extensions are allowed.
structure Weight where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  bound : ℝ → ℝ
  pos : ∀ l, 0 < val l
  meas : Measurable val
  diff : ∀ {l}, 0 < l → HasDerivAt val (slope l) l
  nonneg : ∀ K, 0 ≤ bound K
  growth : ∀ {l K}, 0 < l → l ≤ K → val l * l^4 ≤ bound K
  upper : ∀ {l K}, 0 < l → l ≤ K → slope l ≤ bound K

def raw (D L b : ℝ) := D * (6+1/b^2-7/(b*L))
def gain (w : Weight) (D L b : ℝ) :=
  w.val L * raw D L b + (-(w.slope L)*(1-b^2))/b*D

theorem Weight.increment (w : Weight) {z L K : ℝ} (hz : 0 < z) (hl : z ≤ L) (hk : L ≤ K) :
    w.val L - w.val z ≤ w.bound K * (L-z) := by
  rcases hl.eq_or_lt with rfl|h
  · simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope w.val w.slope h
    (fun x hx => (w.diff (hz.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => w.diff (hz.trans hx.1))
  exact (div_le_iff₀ (sub_pos.mpr h)).mp
    (he ▸ w.upper (hz.trans hx.1) (hx.2.le.trans hk) : (w.val L - w.val z)/(L-z) ≤ w.bound K)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
/-- 在深度 r 的截面上，沿弦后退 t，新的入射余弦为 a。
k 是严格小于 1 的形算子下界。 -/
structure Hit (D L b r k K J t a : ℝ) : Prop where
  step : t ∈ Ioo 0 L
  pos : 0 < a
  near : b*t ≤ 2*r
  depth : r ≤ b*t
  quadratic : b*t ≤ r + K*t^2
  angle : a ≤ b - k*(1-b^2)*t
  area : D * (1-t/L)^7 * (b/a) * (1+k*r)^7 ≤ J

variable {D L b r k K J t a : ℝ}

theorem seventh_lower {x : ℝ} (hx : -1 ≤ x) : 1 + 7*x ≤ (1+x)^7 := by
  have hx' : 0 ≤ 1+x := by linarith
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ (1+x)^5+2*(1+x)^4+3*(1+x)^3+4*(1+x)^2+5*(1+x)+6 by
    positivity)
  linarith only [h]

theorem Hit.factors (h : Hit D L b r k K J t a)
    (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    1 + k*(1-b^2)*r/b^2 ≤ b/a ∧ 1 + 7*k*r ≤ (1+k*r)^7 := by
  have hp := h.pos
  have hc : 0 ≤ k*(1-b^2) := mul_nonneg hk (by nlinarith)
  have ht := h.step.1
  have ha : a ≤ b := h.angle.trans (sub_le_self _ (mul_nonneg hc ht.le))
  constructor
  · calc
      _ ≤ 1 + k*(1-b^2)*(b*t)/b^2 := by
        gcongr
        exact h.depth
      _ = 1 + k*(1-b^2)*t/b := by field_simp
      _ ≤ 1 + k*(1-b^2)*t/a := by gcongr
      _ ≤ b/a := by
        rw [← le_sub_iff_add_le',div_sub_one hp.ne']
        exact div_le_div_of_nonneg_right (by linarith only [h.angle]) hp.le
  · rw [mul_assoc]
    exact seventh_lower (by linarith [mul_nonneg hk hr.le])

theorem Hit.linear (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    D * (1 - 7*t/L) * (1 + k*(6+1/b^2)*r) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 7*t/L ≤ (1-t/L)^7 := by
    have hh := seventh_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have hm : 1+k*(6+1/b^2)*r ≤ b/a * (1+k*r)^7 := by
    calc
      _ = 1 + k*(1-b^2)*r/b^2 + 7*k*r := by field_simp;ring
      _ ≤ (1+k*(1-b^2)*r/b^2)*(1+7*k*r) := by
        linarith only [mul_nonneg h₃ (show 0 ≤ 7*k*r by positivity)]
      _ ≤ _ := by have ha := h.pos;gcongr
  apply le_trans _ h.area
  rw [mul_assoc (D * (1-t/L)^7)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl hd) hm (by positivity) (by positivity)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {D L b r k K J t a : ℝ}

theorem Hit.step_bound (h : Hit D L b r k K J t a)
    (hb : 0 < b) (hr : 0 < r) (hK : 0 ≤ K) :
    t/r ≤ (1 + 4*K*r/b^2)/b := by
  have h₁ : t ≤ 2*r/b := (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact h.near)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.step.1.le h₁ 2) hK
  rw [div_le_iff₀ hr]
  calc
    _ ≤ (r + K*(2*r/b)^2)/b := (le_div_iff₀ hb).mpr (by linarith only [h.quadratic,h₂])
    _ = _ := by field_simp;ring

def minor (D L b r k K : ℝ) :=
  D * (k*(6+1/b^2) - 7*((1+4*K*r/b^2)/b)/L * (1+k*(6+1/b^2)*r))

theorem Hit.minor_le (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) (hK : 0 ≤ K) :
    minor D L b r k K ≤ (J-D)/r := by
  have hL := h.step.1.trans h.step.2
  have ht := h.step_bound hb hr hK
  calc
    _ ≤ D * (k*(6+1/b^2) - 7*(t/r)/L * (1+k*(6+1/b^2)*r)) := by unfold minor;gcongr
    _ = (D * (1-7*t/L) * (1+k*(6+1/b^2)*r)-D)/r := by field_simp;ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right (h.linear hd hb hu hr hk) D) hr.le

theorem minor_limit {r k : ℕ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hr : Tendsto r atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1)) :
    Tendsto (fun n => minor D L b (r n) (k n) K) atTop (𝓝 (raw D L b)) := by
  have h : Continuous (fun y : ℝ × ℝ => minor D L b y.1 y.2 K) := by
    unfold minor
    fun_prop
  have he : minor D L b 0 1 K = raw D L b := by
    unfold minor raw
    field_simp
    ring
  rw [← he]
  exact h.continuousAt.tendsto.comp (hr.prodMk_nhds hk)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {D L b r k K J t a : ℝ}

theorem Hit.coarse (h : Hit D L b r k K J t a) (hd : 0 ≤ D)
    (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    D * (1 - 7*t/L) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 7*t/L ≤ (1-t/L)^7 := by
    have hh := seventh_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have h₄ : 1 ≤ b/a := by linarith
  have h₅ : 1 ≤ (1+k*r)^7 := by linarith [show 0 ≤ 7*k*r by positivity]
  have hp := h.pos
  exact (mul_le_mul_of_nonneg_left hl hd).trans
    ((le_mul_of_one_le_right (by positivity) h₄).trans
      ((le_mul_of_one_le_right (by positivity) h₅).trans h.area))


end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
variable {D L b r k K J t a z A : ℝ}

theorem hit_distance (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1) (hs : L ≤ K*b)
    (hr : 0 < r) (h : 7*K*r < L^2) (ht : 0 < t) (hn : b*t ≤ 2*r)
    (hd : r ≤ b*t) (ha : L-t ≤ z+r) (hc : z ≤ L-t+r) :
    0 < z ∧ z ≤ L ∧ L-z ≤ 2*t := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₀ : 2*t < L := by
    apply lt_of_mul_lt_mul_left _ hL.le
    calc
      _ = 2*L*t := by ring
      _ ≤ 2*(K*b)*t := by gcongr
      _ = 2*K*(b*t) := by ring
      _ ≤ 2*K*(2*r) := by gcongr
      _ < L*L := by linarith only [h, mul_pos hK hr]
  have h₁ := hd.trans (mul_le_of_le_one_left ht.le hu)
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₀,h₁,ha,hc]

theorem density_bound (hL : 0 < L) (hb : 0 < b) (hD : D*b ≤ L^7) (hs : L ≤ K*b) :
    D ≤ K*L^6 := by
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ L^7 := hD
    _ = L*L^6 := by ring
    _ ≤ K*b*L^6 := by gcongr
    _ = _ := by ring

theorem weighted_bound (w : Weight) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1)
    (hD : D*b ≤ L^7) (hs : L ≤ K*b) :
    w.val L * D ≤ K*w.bound K*L^2 := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₁ := hs.trans (mul_le_of_le_one_right hK.le hu)
  calc
    _ ≤ w.val L * (K*L^6) := mul_le_mul_of_nonneg_left (density_bound hL hb hD hs) (w.pos _).le
    _ = K*(w.val L * L^4)*L^2 := by ring
    _ ≤ _ := by gcongr; exact w.growth hL h₁

def lossBound (w : Weight) (K : ℝ) := 14*K^2*w.bound K+4*w.bound K*K^7

theorem uniform_loss (w : Weight) (hd : 0 ≤ D) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1)
    (hD : D*b ≤ L^7) (hs : L ≤ K*b)
    (hr : 0 < r) (hk : 0 ≤ k) (hJ : 0 ≤ J)
    (H : 7*K*r < L^2 → ∃ t a A z, Hit D L b r k K A t a ∧
        0 ≤ A ∧ 0 < z ∧ z ≤ L ∧ L-z ≤ 2*t ∧ J = w.val z * A) :
    -lossBound w K ≤ (J-w.val L*D)/r := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₂ := weighted_bound w hL hb hu hD hs
  have hn := w.nonneg K
  have hw := w.pos L
  have h₁ := hs.trans (mul_le_of_le_one_right hK.le hu)
  unfold lossBound
  apply (le_div_iff₀ hr).mpr
  by_cases h : 7*K*r < L^2
  · obtain ⟨t,a,A,z,h',ha,hz,hz',htz,rfl⟩ := H h
    have ht := h'.step.1
    have h₃ : w.val L*D*(7*t/L) ≤ 14*K^2*w.bound K*r := by
      calc
        _ ≤ K*w.bound K*L^2*(7*t/L) := by gcongr
        _ = 7*K*w.bound K*L*t := by field_simp
        _ ≤ 7*K*w.bound K*(K*b)*t := by gcongr
        _ = 7*K^2*w.bound K*(b*t) := by ring
        _ ≤ 7*K^2*w.bound K*(2*r) := mul_le_mul_of_nonneg_left h'.near (by positivity)
        _ = _ := by ring
    have htD : t*D ≤ 2*K^7*r := by
      calc
        _ ≤ t*(K*L^6) := by gcongr; exact density_bound hL hb hD hs
        _ = t*K*L^5*L := by ring
        _ ≤ t*K*K^5*(K*b) := by gcongr
        _ = K^7*(b*t) := by ring
        _ ≤ K^7*(2*r) := mul_le_mul_of_nonneg_left h'.near (by positivity)
        _ = _ := by ring
    let q := min (w.val L) (w.val z)
    have hq : 0 ≤ q := le_min hw.le (w.pos _).le
    have hq₁ : q ≤ w.val L := min_le_left _ _
    have hq₂ : q ≤ w.val z := min_le_right _ _
    have hq₃ : w.val L - q ≤ w.bound K * (2*t) := by
      rw [sub_le_comm]
      refine le_min (sub_le_self _ (by positivity)) (sub_le_comm.mp ?_)
      exact (w.increment hz hz' h₁).trans (mul_le_mul_of_nonneg_left htz hn)
    have h₄ := (mul_le_mul_of_nonneg_left (h'.coarse hd hb hu hr hk) hq).trans
      (mul_le_mul_of_nonneg_right hq₂ ha)
    have h₅ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq₁ hd)
      (show 0 ≤ 7*t/L by positivity)).trans h₃
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_right hq₃ hd,
      mul_le_mul_of_nonneg_left htD hn]
  · have h₃ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity : 0 ≤ K*w.bound K)
    linarith only [h₂,h₃,hJ,show 0 ≤ K^2*w.bound K*r by positivity,
      show 0 ≤ w.bound K*K^7*r by positivity]

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

variable {D L b r k K t a z A : ℝ}



theorem weight_slope (w : Weight) {Z : ℝ → ℝ} (hL : 0 < L)
    (hz : Tendsto (fun t => (L - Z t)/t) (𝓝[>] 0) (𝓝 (1-b^2))) :
    Tendsto (fun t => (w.val (Z t)-w.val L)/t) (𝓝[>] 0)
      (𝓝 (-(w.slope L)*(1-b^2))) := by
  let p := w.slope L
  let S := Function.update (slope w.val L) L p
  have H : ContinuousAt S L :=
    continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp (w.diff hL))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hZ : Tendsto Z (𝓝[>] 0) (𝓝 L) := by
    have he := (hz.mul ht).const_sub L
    rw [mul_zero,sub_zero] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simp only [div_mul_cancel₀ _ (ne_of_gt (show 0 < t from ht')),sub_sub_cancel]
  have hh := H.tendsto.comp hZ
  rw [show S L = p from Function.update_self _ _ _] at hh
  apply (hh.neg.mul hz).congr'
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply,S]
  by_cases h : Z t = L
  · simp [h]
  rw [Function.update_of_ne h, slope_def_field]
  by_cases ht' : t = 0
  · simp [ht']
  have hh' : Z t - L ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring



def WeightedHit (w : Weight) (D L b r k K J : ℝ) (Z : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a A, Hit D L b r k K A t a ∧ 0 ≤ A ∧ 0 < Z t ∧ Z t ≤ L ∧ L-Z t ≤ 2*t ∧ J = w.val (Z t) * A

theorem lower_seq (w : Weight) {r k J : ℕ → ℝ} {Z : ℝ → ℝ}
    (hd : 0 < D) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1) (hK : 0 ≤ K)
    (hr : Tendsto r atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1))
    (hz : Tendsto (fun t => (L - Z t)/t) (𝓝[>] 0) (𝓝 (1-b^2)))
    (hp : ∀ n, 0 < r n) (hq : ∀ n, 0 < k n)
    (h : ∀ n, 7*K*r n < L^2 → ∃ t, WeightedHit w D L b (r n) (k n) K (J n) Z t) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (gain w D L b)) ∧
      ∀ᶠ n in atTop, a n ≤ (J n - w.val L * D)/r n := by
  have hs (n) : ∃ t, 7*K*r n < L^2 → WeightedHit w D L b (r n) (k n) K (J n) Z t := by
    by_cases h' : 7*K*r n < L^2
    · obtain ⟨t,ht⟩ := h n h'
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun he => False.elim (h' he)⟩
  choose t ht using hs
  have h₀ : Tendsto (fun n => 7*K*r n) atTop (𝓝 0) := by simpa using hr.const_mul (7*K)
  have he := h₀.eventually (gt_mem_nhds (pow_pos hL 2))
  have h₁ : ∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 2*r n/b := by
    filter_upwards [he] with n hn
    obtain ⟨a,A,h',_⟩ := ht n hn
    exact ⟨h'.step.1,(le_div_iff₀ hb).mpr (by rw [mul_comm]; exact h'.near)⟩
  have h₂ : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hr.const_mul 2).div_const b)
      (h₁.mono fun _ h' => h'.1.le) (h₁.mono fun _ h' => h'.2)
  have h₃ : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₂,h₁.mono fun _ h' => h'.1⟩
  have hv := (weight_slope w hL hz).comp h₃
  have hratio : Tendsto (fun n => t n/r n) atTop (𝓝 (1/b)) := by
    have hlim : Tendsto (fun n => (1+4*K*r n/b^2)/b) atTop (𝓝 (1/b)) := by
      simpa using ((((hr.const_mul (4*K)).div_const (b^2)).const_add 1).div_const b)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [he] with n hn
      obtain ⟨a,A,h',_⟩ := ht n hn
      exact (div_le_div_iff₀ hb (hp n)).mpr (by linarith only [h'.depth])
    filter_upwards [he] with n hn
    obtain ⟨a,A,h',_⟩ := ht n hn
    exact h'.step_bound hb (hp n) hK
  have hw : Tendsto (fun n => w.val (Z (t n))) atTop (𝓝 (w.val L)) := by
    have hf := (hv.mul h₂).add_const (w.val L)
    rw [mul_zero,zero_add] at hf
    apply hf.congr'
    filter_upwards [h₁] with n hn
    simp only [Function.comp_apply,div_mul_cancel₀ _ hn.1.ne',sub_add_cancel]
  have hm := minor_limit (K:=K) (D:=D) hL hb hr hk
  have hf := (hw.mul hm).add ((hv.mul hratio).mul_const D)
  rw [show -(w.slope L)*(1-b^2)*(1/b) = -(w.slope L)*(1-b^2)/b by ring] at hf
  refine ⟨_,hf,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨a,A,h',_,_,_,_,heq⟩ := ht n hn
  rw [heq]
  simp only [Function.comp_apply]
  have h₄ := h'.minor_le hd.le hb hu (hp n) (hq n).le hK
  have h₅ := mul_le_mul_of_nonneg_left h₄ (w.pos (Z (t n))).le
  -- Eliminate the difference quotient before taking the limit, without a sign assumption.
  have hn' := h'.step.1
  have hr' := hp n
  apply le_trans (add_le_add h₅ (le_refl _))
  exact le_of_eq (by field_simp; ring)

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem balance {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {W g : S → ℝ} {J : ℕ → S → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hW : Integrable W μ) (hmW : Measurable W) (hmg : Measurable g)
    (hp : ∀ n, 0 < r n) (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (J n)) (hi : ∀ n, Integrable (J n) μ)
    (ha : ∀ n, (∫ x, J n x ∂μ) ≤ ∫ x, W x ∂μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, -C ≤ (J n x - W x) / r n)
    (hg : ∀ᵐ x ∂μ, -C ≤ g x ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (g x)) ∧
        ∀ᶠ n in atTop, a n ≤ (J n x - W x) / r n) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ 0 := by
  let f := fun n x => (J n x - W x) / r n + C
  let P := fun n x => ENNReal.ofReal (f n x)
  let T := fun x => liminf (fun n => P n x) atTop
  have hP (n : ℕ) : Measurable (P n) :=
    ((((hm n).sub hmW).div_const (r n)).add_const C).ennreal_ofReal
  have hu (n : ℕ) : (∫⁻ x, P n x ∂μ) ≤ ENNReal.ofReal (μ.real univ * C) := by
    have hv : Integrable (fun x => (J n x - W x) / r n) μ := ((hi n).sub hW).div_const (r n)
    have hF : Integrable (f n) μ := hv.add (integrable_const C)
    have hn : 0 ≤ᵐ[μ] f n := (hb n).mono fun _ h => neg_le_iff_add_nonneg.mp h
    unfold P
    rw [← ofReal_integral_eq_lintegral_ofReal hF hn]
    apply ENNReal.ofReal_le_ofReal
    unfold f
    rw [integral_add hv (integrable_const C),integral_div,integral_sub (hi n) hW,integral_const,
      smul_eq_mul]
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha n)) (hp n).le)
  have hl : (∫⁻ x, T x ∂μ) ≤ ENNReal.ofReal (μ.real univ * C) :=
    (lintegral_liminf_le' (fun n => (hP n).aemeasurable)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hu).frequently)
  have hk : ∀ᵐ x ∂μ, ENNReal.ofReal (g x + C) ≤ T x := by
    filter_upwards [hg] with x hx
    obtain ⟨a,ha',hb'⟩ := hx.2
    rw [← (ENNReal.tendsto_ofReal (ha'.add_const C)).liminf_eq]
    exact liminf_le_liminf (hb'.mono fun n h => ENNReal.ofReal_le_ofReal (add_le_add_right h C))

  have h₁ := (lintegral_mono_ae hk).trans hl
  have hn : 0 ≤ᵐ[μ] (fun x => g x + C) := hg.mono fun _ hx => neg_le_iff_add_nonneg.mp hx.1
  have hI : Integrable (fun x => g x + C) μ := by
    refine ⟨(hmg.add_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn]
    exact lt_of_le_of_lt h₁ ENNReal.ofReal_lt_top
  have ih : Integrable g μ := by
    exact (hI.sub (integrable_const C)).congr (Eventually.of_forall fun x => add_sub_cancel_right (g x) C)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn,integral_add ih (integrable_const C),
    integral_const,smul_eq_mul,ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg hC)] at h₁
  exact ⟨ih,by linarith⟩

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar

theorem loss_gain (w : Weight) {D L b K : ℝ} (hd : 0 < D) (hL : 0 < L)
    (hb : 0 < b) (hu : b ≤ 1) (hD : D*b ≤ L^7) (hK : 0 < K) (hs : L ≤ K*b) :
    -lossBound w K ≤ gain w D L b := by
  have hl := hs.trans (mul_le_of_le_one_right hK.le hu)
  have hn := w.nonneg K
  have hw := w.pos L
  have he : w.val L * D * (7/(b*L)) ≤ 7*K^2*w.bound K := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ K*w.bound K*L^2*7 := mul_le_mul_of_nonneg_right (weighted_bound w hL hb hu hD hs) (by positivity)
      _ = 7*K*w.bound K*L*L := by ring
      _ ≤ 7*K*w.bound K*L*(K*b) := by gcongr
      _ = _ := by ring
  have hq : D ≤ K^7*b := by
    apply le_trans (density_bound hL hb hD hs)
    calc
      _ = K*L^5*L := by ring
      _ ≤ K*K^5*(K*b) := by gcongr
      _ = _ := by ring
  have h₀ : w.slope L*(1-b^2) ≤ w.bound K :=
    (mul_le_mul_of_nonneg_right (w.upper hL hl) (show 0 ≤ 1-b^2 by nlinarith)).trans
      (mul_le_of_le_one_right hn (by nlinarith))
  have h₁ : w.slope L*(1-b^2)/b*D ≤ w.bound K*K^7 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    exact (mul_le_mul h₀ hq hd.le hn).trans_eq (by ring)
  unfold lossBound gain raw
  rw [neg_mul,neg_div]
  linarith only [he,h₁,show 0 ≤ w.val L*D*(6+1/b^2) by positivity,
    show 0 ≤ K^2*w.bound K by positivity, show 0 ≤ w.bound K*K^7 by positivity]

/-- 满测正则方向上的内移比较。Z x t 是从极点到回退 t 后的投影足点的距离。
极限只在固定方向上成立，不要求对方向一致。 -/
def Slices (w : Weight) {S : Type*} [MeasurableSpace S] (μ : Measure S) (D L b : S → ℝ) : Prop :=
  ∃ K > 0, ∃ Z : S → ℝ → ℝ,
    (∀ x, 0 < D x → L x ≤ K*b x) ∧
    (∀ x, 0 < D x → Tendsto (fun t => (L x - Z x t)/t) (𝓝[>] 0) (𝓝 (1-(b x)^2))) ∧
    Measurable (fun x => w.val (L x) * D x) ∧
    Integrable (fun x => w.val (L x) * D x) μ ∧
    ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ J : S → ℝ, Measurable J ∧ Integrable J μ ∧
        (∫ x, J x ∂μ) ≤ (∫ x, w.val (L x) * D x ∂μ) ∧
        ∀ x, 0 ≤ J x ∧ (0 < D x → 7*K*r < (L x)^2 →
          ∃ t, WeightedHit w (D x) (L x) (b x) r k K (J x) (Z x) t)

theorem small_steps {P : ℝ → ℝ → Prop}
    (h : ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ), P k r) :
    ∃ k r : ℕ → ℝ, Tendsto k atTop (𝓝 1) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, 0 < k n ∧ 0 < r n ∧ P (k n) (r n) := by
  obtain ⟨u,_,H,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let k := fun n => 1/(1+u n)
  have hk (n) : k n ∈ Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr (by linarith [H n]),(div_lt_one (by linarith [H n])).mpr (by linarith [H n])⟩
  have h₁ (n) : ∃ r ∈ Ioo 0 (u n), P (k n) r :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (H n))).and (h _ (hk n))).exists
  choose r hr hr' using h₁
  refine ⟨k,r,?_,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hr i).1.le) (fun i => (hr i).2.le),fun n => ⟨(hk n).1,(hr n).1,hr' n⟩⟩
  simpa only [add_zero,div_one] using
    (tendsto_const_nhds (x:=(1:ℝ))).div (tendsto_const_nhds (x:=(1:ℝ)) |>.add ht) (by norm_num)

theorem Slices.estimate {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {D L b : S → ℝ} {w : Weight} (H : Slices w μ D L b)
    (mg : Measurable (fun x => gain w (D x) (L x) (b x))) (hn : ∀ x, 0 ≤ D x)
    (h : ∀ x, 0 < D x → 0 < L x ∧ 0 < b x ∧ b x ≤ 1 ∧ D x * b x ≤ L x ^ 7) :
    Integrable (fun x => gain w (D x) (L x) (b x)) μ ∧
    (∫ x, gain w (D x) (L x) (b x) ∂μ) ≤ 0 := by
  obtain ⟨K,hK,Z,hs,hz,hW,iW,h₀⟩ := H
  obtain ⟨k,r,hk,hr,h₁⟩ := small_steps h₀
  have hp n := (h₁ n).2.1
  choose J hm hi ha he using fun n => (h₁ n).2.2
  have hB := w.nonneg K
  have hb (n) : ∀ᵐ x ∂μ, -lossBound w K ≤ (J n x - w.val (L x) * D x)/r n := by
    apply Eventually.of_forall
    intro x
    by_cases hd : 0 < D x
    · obtain ⟨hL,hb',hu,hD⟩ := h x hd
      apply uniform_loss w hd.le hL hb' hu hD (hs x hd) (hp n) (h₁ n).1.le (he n x).1
      intro h'
      obtain ⟨t,a,A,hh,ha,hz',hl,hzz,hJ⟩ := (he n x).2 hd h'
      exact ⟨t,a,A,Z x t,hh,ha,hz',hl,hzz,hJ⟩
    · rw [le_antisymm (le_of_not_gt hd) (hn x),mul_zero,sub_zero]
      exact (neg_nonpos.mpr (by unfold lossBound; positivity)).trans
        (div_nonneg (he n x).1 (hp n).le)

  let C := lossBound w K + lossBound w K
  have hl : 0 ≤ lossBound w K := by unfold lossBound; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  refine balance iW hW mg hp hc hm hi ha ?_ ?_
  · intro n
    exact (hb n).mono fun x hx => le_trans
      (neg_le_neg (le_add_of_nonneg_right (by positivity))) hx
  apply Eventually.of_forall
  intro x
  by_cases hd : 0 < D x
  · obtain ⟨hL,hb',hu,hD⟩ := h x hd
    exact ⟨le_trans (neg_le_neg (le_add_of_nonneg_left hl))
        (loss_gain w hd hL hb' hu hD hK (hs x hd)),
      lower_seq w hd hL hb' hu hK.le hr hk (hz x hd) hp (fun n => (h₁ n).1)
        (fun n => (he n x).2 hd)⟩
  · have he' := le_antisymm (le_of_not_gt hd) (hn x)
    simp only [he',gain,raw,zero_mul,mul_zero,add_zero]
    refine ⟨neg_nonpos.mpr hc,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
    rw [sub_zero]
    exact div_nonneg (he n x).1 (hp n).le

end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
open MetricVolume Function
variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Y} {D : X → ℝ} {R : Set X} {μ : Measure X} {ν : Measure Y}

omit [MetricSpace X] [MetricSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem total_mass [IsFiniteMeasure ν]
    (hF : Measurable F) (hD : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (he : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x))) :
    Integrable D μ ∧ (∫ x, D x ∂μ) = ν.real univ := by
  have hw : (∫⁻ x, ENNReal.ofReal (D x) ∂μ) = ν univ := by
    rw [he,Measure.map_apply hF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h₀ : 0 ≤ᵐ[μ] D := Eventually.of_forall hn
  have hi : Integrable D μ := ⟨hD.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hw ▸ measure_lt_top _ _)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hw
  exact ⟨hi,by rw [measureReal_def,← hw,ENNReal.toReal_ofReal (integral_nonneg hn)]⟩

theorem transfer [Nonempty X] (d : RegularMap E F D R)
    (he : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hf : ∀ᵐ y ∂ν, y ∈ F '' R) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂ν, ∃ x ∈ R, F x = y ∧ P x := by
  classical
  let z := Classical.choice (inferInstance : Nonempty X)
  let G := fun y => if y ∈ F '' R then invFunOn F R y else z
  have hG (x : X) (hx : x ∈ R) : G (F x) = x := by
    obtain ⟨ha,hb⟩ := invFunOn_pos (mem_image_of_mem F hx)
    simp only [G,if_pos (mem_image_of_mem F hx),d.inj ha hx hb]
  have hm : Measurable G := by
    apply measurable_default (d.open_image d.op Subset.rfl) _ (y:=z)
    · exact fun y hy => if_neg hy
    rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,hG x hx]
    apply tendsto_def.mpr
    intro V hV
    apply mem_of_superset (d.differential.maps x hx (R ∩ V) (inter_mem (d.op.mem_nhds hx) hV))
    rintro _ ⟨u,hu,rfl⟩
    exact show G (F u) ∈ V by rw [hG u hu.1];exact hu.2
  have h₁ : Measure.map G ν = μ.withDensity (fun x => ENNReal.ofReal (D x)) := by
    rw [he,Measure.map_map hm d.mx]
    refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
    apply (ae_withDensity_iff d.mw.ennreal_ofReal).mpr
    apply Eventually.of_forall
    intro x hx
    exact hG x (by by_contra h';simp [d.zero x h'] at hx)
  have h₂ : ∀ᵐ x ∂Measure.map G ν, P x := by
    rw [h₁]
    exact (ae_withDensity_iff d.mw.ennreal_ofReal).mpr (h.mono fun _ hx _ => hx)
  filter_upwards [hf,ae_of_ae_map hm.aemeasurable h₂] with y hy hp
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨x,hx,rfl,by rwa [hG x hx] at hp⟩


end BoundaryArea.Collar
end

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
/-- 非负权的拉回。这里只使用可测性，允许先在扩展实数中取积分。 -/
theorem weighted_change {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} {D : X → ℝ} {W : Y → ℝ}
    (hm : Measurable F) (hd : Measurable D) (hw : Measurable W)
    (hn : ∀ y, 0 ≤ W y)
    (hf : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x))) :
    (∫⁻ x, ENNReal.ofReal (W (F x) * D x) ∂μ) = ∫⁻ y, ENNReal.ofReal (W y) ∂ν := by
  rw [hf,lintegral_map hw.ennreal_ofReal hm,
    lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal
      (show Measurable (fun a => ENNReal.ofReal (W (F a))) from (hw.comp hm).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,ENNReal.ofReal_mul (hn _),mul_comm]

theorem weighted_integrable (w : Weight) {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {D L b : X → ℝ} {K : ℝ} (hK : 0 < K) (hmD : Measurable D) (hmL : Measurable L)
    (hn : ∀ x, 0 ≤ D x)
    (h : ∀ x, 0 < D x → 0 < L x ∧ 0 < b x ∧ b x ≤ 1 ∧ D x * b x ≤ L x ^ 7)
    (hs : ∀ x, 0 < D x → L x ≤ K*b x) :
    Integrable (fun x => w.val (L x) * D x) μ := by
  have hB := w.nonneg K
  apply (integrable_const (K*w.bound K*K^2)).mono'
    ((w.meas.comp hmL).mul hmD).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w.pos _).le (hn x))]
  by_cases hd : 0 < D x
  · obtain ⟨hl,hb,hu,hD⟩ := h x hd
    have h' := (hs x hd).trans (mul_le_of_le_one_right hK.le hu)
    exact (weighted_bound w hl hb hu hD (hs x hd)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h' 2) (by positivity))
  · rw [le_antisymm (le_of_not_gt hd) (hn x),mul_zero]; positivity

/-- 截面只需单射，原出口需要满测。通过在像集上限制测度得到积分方向。 -/
theorem weighted_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ σ : Measure X} {ν : Measure Y} {F G : X → Y} {D J : X → ℝ} {W : Y → ℝ}
    (hs : μ ≤ σ) (hw : Measurable W) (hn : ∀ y, 0 ≤ W y)
    (hf : Measurable F) (hd : Measurable D) (hp : ∀ x, 0 ≤ D x)
    (hF : ν = Measure.map F (μ.withDensity fun x => ENNReal.ofReal (D x)))
    (hi : Integrable (fun x => W (F x) * D x) μ)
    (hg : Measurable G) (hj : Measurable J) (hq : ∀ x, 0 ≤ J x)
    {R : Set Y}
    (hG : ν.restrict R = Measure.map G (σ.withDensity fun x => ENNReal.ofReal (J x))) :
    Integrable (fun x => W (G x) * J x) μ ∧
      (∫ x, W (G x) * J x ∂μ) ≤ (∫ x, W (F x) * D x ∂μ) := by
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ W (F x) * D x :=
    Eventually.of_forall fun x => mul_nonneg (hn _) (hp x)
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ W (G x) * J x :=
    Eventually.of_forall fun x => mul_nonneg (hn _) (hq x)
  have he : (∫⁻ x, ENNReal.ofReal (W (G x)*J x) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (W (F x)*D x) ∂μ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (W (G x)*J x) ∂σ := lintegral_mono' hs le_rfl
      _ = ∫⁻ y, ENNReal.ofReal (W y) ∂ν.restrict R := weighted_change hg hj hw hn hG
      _ ≤ ∫⁻ y, ENNReal.ofReal (W y) ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := (weighted_change hf hd hw hn hF).symm
  have hi' : Integrable (fun x => W (G x) * J x) μ :=
    ⟨((hw.comp hg).mul hj).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₁).mpr
      (he.trans_lt ((hasFiniteIntegral_iff_ofReal h₀).mp hi.hasFiniteIntegral))⟩
  refine ⟨hi',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' h₁,
      ← ofReal_integral_eq_lintegral_ofReal hi h₀] at he
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₀)).mp he

end BoundaryArea.Collar
end
