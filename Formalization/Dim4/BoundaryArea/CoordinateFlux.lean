import BoundaryArea.Translation
import BoundaryArea.ChartImage
import BoundaryArea.Parametrization

/-! 局部场的一项。把坐标体积密度乘进场的分量 f，g 为该分量的方向导数。
w 为从曲面到欧氏坐标的面积因子。 -/
noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace BoundaryArea.Weak
open MetricVolume Intrinsic

abbrev area (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S] :=
  (μH[((3:ℕ):ℝ)] : Measure S)

structure Component (S : Type*) [MetricSpace S] where
  U : Set S
  P : S → Space 3
  w : S → ℝ
  chart : RegularMap (Space 3) P w U
  e : Space 3
  f : Space 3 → ℝ
  g : Space 3 → ℝ
  cf : Continuous f
  cg : Continuous g
  sf : HasCompactSupport f
  sg : HasCompactSupport g
  inside : Function.support g ⊆ P '' U
  diff : ∀ x : Space 3, ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • e)) (g (x+t • e)) t

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
namespace Component
variable (q : Component S)

def density (x : S) := ENNReal.ofReal (q.w x)
def term (x : S) := q.g (q.P x) * (q.density x).toReal

theorem formula :
    (area (Space 3)).restrict (q.P '' q.U) = Measure.map q.P ((area S).withDensity q.density) :=
  q.chart.differential.change.image (m:=3) (by simp [Space]) q.chart.mx q.chart.mw.ennreal_ofReal

theorem integrable : Integrable q.term (area S) := by
  haveI : (area (Space 3)).IsAddHaarMeasure := by
    simpa [area,Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space 3):ℝ)] : Measure (Space 3)).IsAddHaarMeasure)
  have h : Integrable q.g ((area (Space 3)).restrict (q.P '' q.U)) :=
    (q.cg.integrable_of_hasCompactSupport q.sg).integrableOn
  rw [q.formula,integrable_map_measure q.cg.aestronglyMeasurable q.chart.mx.aemeasurable] at h
  exact (integrable_withDensity_iff q.chart.mw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h

theorem integral : ∫ x, q.term x ∂area S = 0 := by
  haveI : (area (Space 3)).IsAddHaarMeasure := by
    simpa [area,Space] using (inferInstance :
      (μH[(Module.finrank ℝ (Space 3):ℝ)] : Measure (Space 3)).IsAddHaarMeasure)
  have h := translation (area (Space 3)) q.e q.f q.g q.cf q.cg q.sf q.sg q.diff
  have hi : (∫ z in q.P '' q.U, q.g z ∂area (Space 3)) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => Function.notMem_support.mp (fun h => hz (q.inside h)))).trans h
  rw [q.formula,integral_map q.chart.mx.aemeasurable q.cg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (show Measurable q.density from q.chart.mw.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [term,density,smul_eq_mul,mul_comm] using hi

end Component

def LocalDivergence (d : S → ℝ) : Prop :=
  ∃ (N : ℕ) (q : Fin N → Component S), ∀ᵐ x ∂area S, d x = ∑ i, (q i).term x

theorem LocalDivergence.stokes {d : S → ℝ} (h : LocalDivergence d) :
    (∫ x, d x ∂area S) = 0 := by
  obtain ⟨N,q,hq⟩ := h
  rw [integral_congr_ae hq,integral_finset_sum _ (fun i _ => (q i).integrable)]
  simp [Component.integral]

end BoundaryArea.Weak
