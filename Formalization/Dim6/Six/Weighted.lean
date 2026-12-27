import BoundaryArea.Action
import BoundaryArea.AlignFrame
import BoundaryArea.Bending
import BoundaryArea.ChangeOfArea
import BoundaryArea.ChartImage
import BoundaryArea.ChartLipschitz
import BoundaryArea.ChartMetric
import BoundaryArea.ChartWeights
import BoundaryArea.Column
import BoundaryArea.Components
import BoundaryArea.CovariantPath
import BoundaryArea.CurvatureForm
import BoundaryArea.DirectionJet
import BoundaryArea.DiskMap
import BoundaryArea.DiskStay
import BoundaryArea.ExpPolar
import BoundaryArea.Forms
import BoundaryArea.GeoDependence
import BoundaryArea.GeoSpray
import BoundaryArea.InteriorChart
import BoundaryArea.InverseWeight
import BoundaryArea.Koszul
import BoundaryArea.LaunchMatrix
import BoundaryArea.LinearIVP
import BoundaryArea.LocalBounds
import BoundaryArea.LocalVariation
import BoundaryArea.LogGradient
import BoundaryArea.LogLinear
import BoundaryArea.NormalCoordinates
import BoundaryArea.NormalData
import BoundaryArea.NormalDisk
import BoundaryArea.OnePole
import BoundaryArea.Parametrization
import BoundaryArea.PicardLocal
import BoundaryArea.Polar
import BoundaryArea.PropagateEq
import BoundaryArea.PullCurvature
import BoundaryArea.PushColumn
import BoundaryArea.Reciprocal
import BoundaryArea.Scale
import BoundaryArea.Semiconcave
import BoundaryArea.Shortest
import BoundaryArea.Slices
import BoundaryArea.SoftNorm
import BoundaryArea.StrictVolume
import BoundaryArea.TensorSymmetry
import BoundaryArea.Trajectories
import BoundaryArea.Translation
import BoundaryArea.TransverseExpand
import BoundaryArea.UnitSegment
import BoundaryArea.UnitTangent
import BoundaryArea.VelocityHeight
import BoundaryArea.WallMetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian


/-! ## WFatou -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
theorem balance {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {D W g : S → ℝ} {J : ℕ → S → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hD : Integrable D μ) (hW : Integrable W μ) (hmW : Measurable W) (hd : ∀ᵐ x ∂μ, 0 ≤ D x)
    (hp : ∀ n, 0 < r n) (hC : 8 ≤ C)
    (hm : ∀ n, Measurable (J n)) (hi : ∀ n, Integrable (J n) μ)
    (ha : ∀ n, (∫ x, J n x ∂μ) ≤ ∫ x, W x ∂μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, -C ≤ (J n x - W x) / r n)
    (hg : ∀ᵐ x ∂μ, 4 * D x - 8 ≤ g x ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (g x)) ∧
        ∀ᶠ n in atTop, a n ≤ (J n x - W x) / r n) :
    (∫ x, D x ∂μ) ≤ 2 * μ.real univ ∧
    ((∫ x, D x ∂μ) = 2 * μ.real univ → ∀ᵐ x ∂μ, g x = 4 * D x - 8) := by
  let f := fun n x => (J n x - W x) / r n + C
  let P := fun n x => ENNReal.ofReal (f n x)
  let B := fun x => 4 * D x - 8 + C
  let Q := fun x => ENNReal.ofReal (B x)
  let T := fun x => liminf (fun n => P n x) atTop
  have hP (n : ℕ) : Measurable (P n) :=
    ((((hm n).sub hmW).div_const (r n)).add_const C).ennreal_ofReal
  have hT : Measurable T := Measurable.liminf hP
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
  have hQ : Q ≤ᵐ[μ] T := by
    filter_upwards [hk,hg] with x hx hy
    exact (ENNReal.ofReal_le_ofReal (add_le_add_right hy.1 C)).trans hx
  have hn : 0 ≤ᵐ[μ] B := by
    filter_upwards [hd] with x hx
    change 0 ≤ 4 * D x - 8 + C
    linarith
  have ih : Integrable (fun x => 4 * D x - 8) μ := (hD.const_mul 4).sub (integrable_const (8:ℝ))
  have hI : Integrable B μ := ih.add (integrable_const C)
  have hB : (∫⁻ x, Q x ∂μ) =
      ENNReal.ofReal (4 * (∫ x, D x ∂μ) - μ.real univ * 8 + μ.real univ * C) := by
    unfold Q
    rw [← ofReal_integral_eq_lintegral_ofReal hI hn]
    unfold B
    rw [integral_add ih (integrable_const C),integral_sub (hD.const_mul 4) (integrable_const (8:ℝ)),
      integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  have h₁ := (lintegral_mono_ae hQ).trans hl
  rw [hB,ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg (by linarith))] at h₁
  refine ⟨by linarith,fun he => ?_⟩
  have h₂ : Q =ᵐ[μ] T := ae_eq_of_ae_le_of_lintegral_le hQ (by rw [hB];exact ENNReal.ofReal_ne_top)
    hT.aemeasurable (hl.trans (by rw [hB,he];ring_nf;exact le_rfl))
  filter_upwards [hk,h₂,hn,hg] with x hx he' hn' hg'
  have hh : g x + C ≤ B x :=
    (ENNReal.ofReal_le_ofReal_iff hn').mp (hx.trans_eq he'.symm)
  unfold B at hh
  exact le_antisymm (by linarith) hg'.1


end BoundaryArea.Collar
end
end

/-! ## WGain -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
/-- 六维使用真实弦长作自变量。值在 L = 0 时由 Lean 的全域除法约定给出。
只有正则方向使用差商，零雅可比的方向不贡献质量。 -/
def weight (L : ℝ) : ℝ := 1 + 2 / L^2

theorem weight_pos (L : ℝ) : 0 < weight L := by
  unfold weight
  positivity

theorem weight_measurable : Measurable weight := by
  unfold weight
  fun_prop

def raw (D L b : ℝ) := D * (4 + 1 / b^2 - 5 / (b*L))

def gain (D L b : ℝ) :=
  weight L * raw D L b + 4 * (1-b^2) / (L^3 * b) * D

/-- 乘以严格正的分母后，亏量恰为体积比较亏量和弦长偏差平方之和。 -/
theorem gain_identity {D L b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    (gain D L b - (4*D-8)) * (b^3*L^5) =
      8*b^3*(L^5-D*b) + D*b*(L-2*b)^2*(L^2*(L-b)+2*L+2*b) := by
  unfold gain weight raw
  field_simp
  ring

theorem gain_gap {D L b : ℝ} (hd : 0 < D) (hL : 0 < L) (hb : 0 < b)
    (hu : b ≤ 1) (h : D * b ≤ L^5) :
    4 * D - 8 ≤ gain D L b ∧
    (gain D L b = 4 * D - 8 → L = 2*b ∧ D * b = L^5) := by
  have hp : 0 < L^2*(L-b)+2*L+2*b := by
    nlinarith only [mul_nonneg hL.le (sq_nonneg (L-1)),
      mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hu),sq_nonneg L,hL,hb]
  have h₀ := gain_identity (D:=D) hL hb
  have h₁ := mul_nonneg (show 0 ≤ 8*b^3 by positivity) (sub_nonneg.mpr h)
  have h₂ := mul_nonneg (mul_nonneg (mul_pos hd hb).le (sq_nonneg (L-2*b))) hp.le
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [h₀]; exact add_nonneg h₁ h₂)
    (by positivity : 0 < b^3*L^5)),?_⟩
  intro he
  rw [he,sub_self,zero_mul] at h₀
  have hz := (add_eq_zero_iff_of_nonneg h₁ h₂).mp h₀.symm
  have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hz.2).resolve_right hp.ne')).resolve_left
    (mul_pos hd hb).ne'
  have hv := (mul_eq_zero.mp hz.1).resolve_left (by positivity)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hs),(sub_eq_zero.mp hv).symm⟩

end BoundaryArea.Collar
end
end

/-! ## WHit -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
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
  area : D * (1-t/L)^5 * (b/a) * (1+k*r)^5 ≤ J

variable {D L b r k K J t a : ℝ}

theorem fifth_lower {x : ℝ} (hx : -1 ≤ x) : 1 + 5*x ≤ (1+x)^5 := by
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ (1+x)^3+2*(1+x)^2+3*(1+x)+4 by
    have : 0 ≤ 1+x := by linarith
    positivity)
  linarith only [h]

theorem Hit.factors (h : Hit D L b r k K J t a)
    (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    1 + k*(1-b^2)*r/b^2 ≤ b/a ∧ 1 + 5*k*r ≤ (1+k*r)^5 := by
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
    exact fifth_lower (by linarith [mul_nonneg hk hr.le])

theorem Hit.linear (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) :
    D * (1 - 5*t/L) * (1 + k*(4 + 1/b^2)*r) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 5*t/L ≤ (1-t/L)^5 := by
    have hh := fifth_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have hm : 1+k*(4+1/b^2)*r ≤ b/a * (1+k*r)^5 := by
    calc
      _ = 1 + k*(1-b^2)*r/b^2 + 5*k*r := by field_simp;ring
      _ ≤ (1+k*(1-b^2)*r/b^2)*(1+5*k*r) := by
        linarith only [mul_nonneg h₃ (show 0 ≤ 5*k*r by positivity)]
      _ ≤ _ := by have ha := h.pos;gcongr
  apply le_trans _ h.area
  rw [mul_assoc (D * (1-t/L)^5)]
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
  D * (k*(4+1/b^2) - 5*((1+4*K*r/b^2)/b)/L * (1+k*(4+1/b^2)*r))

theorem Hit.minor_le (h : Hit D L b r k K J t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) (hK : 0 ≤ K) :
    minor D L b r k K ≤ (J-D)/r := by
  have hL := h.step.1.trans h.step.2
  have ht := h.step_bound hb hr hK
  calc
    _ ≤ D * (k*(4+1/b^2) - 5*(t/r)/L * (1+k*(4+1/b^2)*r)) := by unfold minor;gcongr
    _ = (D * (1-5*t/L) * (1+k*(4+1/b^2)*r)-D)/r := by field_simp;ring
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
    D * (1 - 5*t/L) ≤ J := by
  have hL := h.step.1.trans h.step.2
  have h₀ : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hL).mpr h.step.2.le)
  have hl : 1 - 5*t/L ≤ (1-t/L)^5 := by
    have hh := fifth_lower (x:=-(t/L)) (by linarith)
    convert hh using 1
    ring
  obtain ⟨h₁,h₂⟩ := h.factors hb hu hr hk
  have h₃ : 0 ≤ k*(1-b^2)*r/b^2 := div_nonneg
    (mul_nonneg (mul_nonneg hk (by nlinarith)) hr.le) (sq_nonneg _)
  have h₄ : 1 ≤ b/a := by linarith
  have h₅ : 1 ≤ (1+k*r)^5 := by linarith [show 0 ≤ 5*k*r by positivity]
  have hp := h.pos
  exact (mul_le_mul_of_nonneg_left hl hd).trans
    ((le_mul_of_one_le_right (by positivity) h₄).trans
      ((le_mul_of_one_le_right (by positivity) h₅).trans h.area))


end BoundaryArea.Collar
end
end

/-! ## WLoss -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
variable {D L b r k K J t a z A : ℝ}

theorem weight_tangent (hz : 0 < z) (hL : 0 < L) :
    4*(L-z)/L^3 ≤ weight z - weight L := by
  have h : weight z - weight L - 4*(L-z)/L^3 =
      2*(L-z)^2*(L+2*z)/(z^2*L^3) := by
    unfold weight
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem weight_anti (hz : 0 < z) (hl : z ≤ L) : weight L ≤ weight z := by
  have hL := hz.trans_le hl
  have hd := sub_nonneg.mpr hl
  exact sub_nonneg.mp ((by positivity : 0 ≤ 4*(L-z)/L^3).trans (weight_tangent hz hL))

theorem hit_distance (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1) (hs : L ≤ K*b)
    (hr : 0 < r) (h : 5*K*r < L^2) (ht : 0 < t) (hn : b*t ≤ 2*r)
    (hd : r ≤ b*t) (ha : L-t ≤ z+r) (hc : z ≤ L-t+r) :
    0 < z ∧ z ≤ L := by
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
  constructor <;> linarith only [h₀,h₁,ha,hc]

theorem weighted_bound (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1)
    (hD : D*b ≤ L^5) (hs : L ≤ K*b) :
    weight L * D ≤ K*(K^2+2)*L^2 := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₁ := hs.trans (mul_le_of_le_one_right hK.le hu)
  have h₂ : D ≤ K*L^4 := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ ≤ L^5 := hD
      _ = L*L^4 := by ring
      _ ≤ K*b*L^4 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ weight L * (K*L^4) := mul_le_mul_of_nonneg_left h₂ (weight_pos _).le
    _ = K*(L^2+2)*L^2 := by unfold weight; field_simp
    _ ≤ _ := by gcongr

def lossBound (K : ℝ) := 10*K^2*(K^2+2)+8

theorem uniform_loss (hd : 0 ≤ D) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1)
    (hD : D*b ≤ L^5) (hs : L ≤ K*b)
    (hr : 0 < r) (hk : 0 ≤ k) (hJ : 0 ≤ J)
    (H : 5*K*r < L^2 → ∃ t a A z, Hit D L b r k K A t a ∧
        0 ≤ A ∧ 0 < z ∧ z ≤ L ∧ J = weight z * A) :
    -lossBound K ≤ (J-weight L*D)/r := by
  have hK := pos_of_mul_pos_left (hL.trans_le hs) hb.le
  have h₂ := weighted_bound hL hb hu hD hs
  have hw := weight_pos L
  unfold lossBound
  apply (le_div_iff₀ hr).mpr
  by_cases h : 5*K*r < L^2
  · obtain ⟨t,a,A,z,h',ha,hz,hz',rfl⟩ := H h
    have ht := h'.step.1
    have h₃ : weight L*D*(5*t/L) ≤ 10*K^2*(K^2+2)*r := by
      calc
        _ ≤ K*(K^2+2)*L^2*(5*t/L) := by gcongr
        _ = 5*K*(K^2+2)*L*t := by field_simp
        _ ≤ 5*K*(K^2+2)*(K*b)*t := by gcongr
        _ = 5*K^2*(K^2+2)*(b*t) := by ring
        _ ≤ 5*K^2*(K^2+2)*(2*r) := mul_le_mul_of_nonneg_left h'.near (by positivity)
        _ = _ := by ring
    have h₄ := (mul_le_mul_of_nonneg_left (h'.coarse hd hb hu hr hk) hw.le).trans
      (mul_le_mul_of_nonneg_right (weight_anti hz hz') ha)
    linarith only [h₄,h₃,hr]
  · have h₃ := mul_le_mul_of_nonneg_left (le_of_not_gt h)
      (by positivity : 0 ≤ K*(K^2+2))
    linarith only [h₂,h₃,hr,hJ,show 0 ≤ K^2*(K^2+2)*r by positivity]

end BoundaryArea.Collar
end
end

/-! ## WLower -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
variable {D L b r k K t a z A : ℝ}

def lower (D L b r k K t v : ℝ) :=
  weight L * minor D L b r k K + 4 * v / (L^3*b) * (D*(1-5*t/L))

theorem lower_le (h : Hit D L b r k K A t a)
    (hd : 0 ≤ D) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (ha : 0 ≤ A) (hz : 0 < z) (hl : z ≤ L) :
    lower D L b r k K t ((L-z)/t) ≤ (weight z * A - weight L * D)/r := by
  have ht := h.step.1
  have hL := ht.trans h.step.2
  have hp := sub_nonneg.mpr hl
  have hh : 4 * ((L-z)/t) / (L^3*b) ≤ (weight z - weight L)/r := by
    calc
      _ = 4*(L-z)/L^3 / (b*t) := by field_simp
      _ ≤ 4*(L-z)/L^3 / r := by gcongr; exact h.depth
      _ ≤ _ := div_le_div_of_nonneg_right (weight_tangent hz hL) hr.le
  have hv := mul_le_mul_of_nonneg_left (h.coarse hd hb hu hr hk)
    (by positivity : 0 ≤ 4 * ((L-z)/t) / (L^3*b))
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h.minor_le hd hb hu hr hk hK)
    (weight_pos L).le) (hv.trans (mul_le_mul_of_nonneg_right hh ha)))
  exact le_of_eq (by ring)

theorem lower_limit {r k t v : ℕ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hr : Tendsto r atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1))
    (ht : Tendsto t atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 (1-b^2))) :
    Tendsto (fun n => lower D L b (r n) (k n) K (t n) (v n)) atTop (𝓝 (gain D L b)) := by
  have h₁ := (minor_limit (K:=K) (D:=D) hL hb hr hk).const_mul (weight L)
  have h₂ : Tendsto (fun n => D*(1-5*t n/L)) atTop (𝓝 D) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((ht.const_mul 5).div_const L)).const_mul D
  exact h₁.add (((hv.const_mul 4).div_const (L^3*b)).mul h₂)

def WeightedHit (D L b r k K J : ℝ) (Z : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a A, Hit D L b r k K A t a ∧ 0 ≤ A ∧ 0 < Z t ∧ Z t ≤ L ∧ J = weight (Z t) * A

theorem lower_seq {r k J : ℕ → ℝ} {Z : ℝ → ℝ}
    (hd : 0 < D) (hL : 0 < L) (hb : 0 < b) (hu : b ≤ 1) (hK : 0 ≤ K)
    (hr : Tendsto r atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1))
    (hz : Tendsto (fun t => (L - Z t)/t) (𝓝[>] 0) (𝓝 (1-b^2)))
    (hp : ∀ n, 0 < r n) (hq : ∀ n, 0 < k n)
    (h : ∀ n, 5*K*r n < L^2 → ∃ t, WeightedHit D L b (r n) (k n) K (J n) Z t) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (gain D L b)) ∧
      ∀ᶠ n in atTop, a n ≤ (J n - weight L * D)/r n := by
  have hs (n) : ∃ t, 5*K*r n < L^2 → WeightedHit D L b (r n) (k n) K (J n) Z t := by
    by_cases h' : 5*K*r n < L^2
    · obtain ⟨t,ht⟩ := h n h'
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun he => False.elim (h' he)⟩
  choose t ht using hs
  have h₀ : Tendsto (fun n => 5*K*r n) atTop (𝓝 0) := by simpa using hr.const_mul (5*K)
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
  refine ⟨_,lower_limit (K:=K) hL hb hr hk h₂ (hz.comp h₃),?_⟩
  filter_upwards [he] with n hn
  obtain ⟨a,A,h',hA,hz',hl,heq⟩ := ht n hn
  rw [heq]
  exact lower_le h' hd.le hb hu (hp n) (hq n).le hK hA hz' hl

end BoundaryArea.Collar
end
end

/-! ## WEstimate -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace BoundaryArea.Collar
/-- 满测正则方向上的内移比较。Z x t 是从极点到回退 t 后的投影足点的距离。
极限只在固定方向上成立，不要求对方向一致。 -/
def Slices {S : Type*} [MeasurableSpace S] (μ : Measure S) (D L b : S → ℝ) : Prop :=
  ∃ K > 0, ∃ Z : S → ℝ → ℝ,
    (∀ x, 0 < D x → L x ≤ K*b x) ∧
    (∀ x, 0 < D x → Tendsto (fun t => (L x - Z x t)/t) (𝓝[>] 0) (𝓝 (1-(b x)^2))) ∧
    Measurable (fun x => weight (L x) * D x) ∧
    Integrable (fun x => weight (L x) * D x) μ ∧
    ∀ k ∈ Ioo (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ J : S → ℝ, Measurable J ∧ Integrable J μ ∧
        (∫ x, J x ∂μ) ≤ (∫ x, weight (L x) * D x ∂μ) ∧
        ∀ x, 0 ≤ J x ∧ (0 < D x → 5*K*r < (L x)^2 →
          ∃ t, WeightedHit (D x) (L x) (b x) r k K (J x) (Z x) t)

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
    {D L b : S → ℝ} (H : Slices μ D L b)
    (hiD : Integrable D μ) (hn : ∀ x, 0 ≤ D x)
    (h : ∀ x, 0 < D x → 0 < L x ∧ 0 < b x ∧ b x ≤ 1 ∧ D x * b x ≤ L x ^ 5) :
    (∫ x, D x ∂μ) ≤ 2 * μ.real univ ∧
    ((∫ x, D x ∂μ) = 2 * μ.real univ →
      ∀ᵐ x ∂μ, 0 < D x ∧ L x = 2*b x ∧ D x * b x = L x ^ 5) := by
  obtain ⟨K,hK,Z,hs,hz,hW,iW,h₀⟩ := H
  obtain ⟨k,r,hk,hr,h₁⟩ := small_steps h₀
  have hp n := (h₁ n).2.1
  choose J hm hi ha he using fun n => (h₁ n).2.2
  let g := fun x => gain (D x) (L x) (b x)
  have hb (n) : ∀ᵐ x ∂μ, -lossBound K ≤ (J n x - weight (L x) * D x)/r n := by
    apply Eventually.of_forall
    intro x
    by_cases hd : 0 < D x
    · obtain ⟨hL,hb',hu,hD⟩ := h x hd
      apply uniform_loss hd.le hL hb' hu hD (hs x hd) (hp n) (h₁ n).1.le (he n x).1
      intro h'
      obtain ⟨t,a,A,hh,ha,hz',hl,hJ⟩ := (he n x).2 hd h'
      exact ⟨t,a,A,Z x t,hh,ha,hz',hl,hJ⟩
    · rw [le_antisymm (le_of_not_gt hd) (hn x),mul_zero,sub_zero]
      exact (neg_nonpos.mpr (by unfold lossBound; positivity)).trans
        (div_nonneg (he n x).1 (hp n).le)
  have hg : ∀ᵐ x ∂μ, 4 * D x - 8 ≤ g x ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (g x)) ∧
        ∀ᶠ n in atTop, a n ≤ (J n x - weight (L x) * D x) / r n := by
    apply Eventually.of_forall
    intro x
    by_cases hd : 0 < D x
    · obtain ⟨hL,hb',hu,hD⟩ := h x hd
      exact ⟨(gain_gap hd hL hb' hu hD).1,
        lower_seq hd hL hb' hu hK.le hr hk (hz x hd) hp (fun n => (h₁ n).1)
          (fun n => (he n x).2 hd)⟩
    · have he' := le_antisymm (le_of_not_gt hd) (hn x)
      have h' : g x = 0 := by simp [g,gain,raw,he']
      rw [h',he']
      refine ⟨by norm_num,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
      rw [mul_zero,sub_zero];exact div_nonneg (he n x).1 (hp n).le
  have hC : 8 ≤ lossBound K := le_add_of_nonneg_left (by positivity)
  obtain ⟨h₃,h₄⟩ := balance hiD iW hW (Eventually.of_forall hn) hp hC hm hi ha hb hg
  refine ⟨h₃,fun ha' => ?_⟩
  filter_upwards [h₄ ha'] with x hx
  have hd : 0 < D x := by
    by_contra h'
    have hz' := le_antisymm (le_of_not_gt h') (hn x)
    norm_num [g,gain,raw,hz'] at hx
  obtain ⟨hL,hb',hu,hD⟩ := h x hd
  exact ⟨hd,(gain_gap hd hL hb' hu hD).2 hx⟩

end BoundaryArea.Collar
end
end

/-! ## WTransfer -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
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
end

/-! ## WMass -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
noncomputable section
set_option maxHeartbeats 1900000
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

theorem weighted_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {D L b : X → ℝ} {K : ℝ} (hK : 0 < K) (hmD : Measurable D) (hmL : Measurable L)
    (hn : ∀ x, 0 ≤ D x)
    (h : ∀ x, 0 < D x → 0 < L x ∧ 0 < b x ∧ b x ≤ 1 ∧ D x * b x ≤ L x ^ 5)
    (hs : ∀ x, 0 < D x → L x ≤ K*b x) :
    Integrable (fun x => weight (L x) * D x) μ := by
  apply (integrable_const (K*(K^2+2)*K^2)).mono'
    ((weight_measurable.comp hmL).mul hmD).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _).le (hn x))]
  by_cases hd : 0 < D x
  · obtain ⟨hl,hb,hu,hD⟩ := h x hd
    have h' := (hs x hd).trans (mul_le_of_le_one_right hK.le hu)
    exact (weighted_bound hl hb hu hD (hs x hd)).trans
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
end
