import BoundaryArea.Angular
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# 把欧氏换元公式逐张拼接为流形上需要的推前测度恒等式
坐标图可重叠，但用于积分的区域应先作可测分割。
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace BoundaryArea.Atlas
variable {S U V : Type*} [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V]
    {X : U → S} {w : U → ℝ≥0∞}

theorem move_density {i : V → U} (hi : Measurable i) (hw : Measurable w) (ν : Measure V) :
    (Measure.map i ν).withDensity w = Measure.map i (ν.withDensity (w ∘ i)) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hi hs, withDensity_apply _ (hi hs),
    setLIntegral_map hs hw hi]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- 局部坐标 i,j 分别参数化角区域和端点区域。α,β 为相应坐标体积密度。
    f 是端点映射 X 在这两张坐标图下的表示。 -/
structure Patch (ν : Measure E) (X : U → S) (w : U → ℝ≥0∞) where
  Ω : Set E
  i : E → U
  j : E → S
  f : E → E
  df : E → E →L[ℝ] E
  α : E → ℝ≥0∞
  β : E → ℝ≥0∞
  mΩ : MeasurableSet Ω
  mi : Measurable i
  mj : Measurable j
  mf : Measurable f
  mα : Measurable α
  mβ : Measurable β
  md : Measurable (fun x => ENNReal.ofReal |(df x).det|)
  deriv : ∀ x ∈ Ω, HasFDerivWithinAt f (df x) Ω x
  inj : InjOn f Ω
  comm : ∀ x ∈ Ω, j (f x) = X (i x)
  changeFrame : ∀ x ∈ Ω, ENNReal.ofReal |(df x).det| * β (f x) = α x * w (i x)

namespace Patch
variable {ν : Measure E} (p : Patch ν X w)

def source := Measure.map p.i ((ν.restrict p.Ω).withDensity p.α)
def target := Measure.map p.j ((ν.restrict (p.f '' p.Ω)).withDensity p.β)

theorem formula [ν.IsAddHaarMeasure] (hX : Measurable X) (hw : Measurable w) :
    p.target = Measure.map X (p.source.withDensity w) := by
  have hf := map_withDensity_abs_det_fderiv_eq_addHaar ν p.mΩ.nullMeasurableSet p.deriv p.inj
  unfold target source
  rw [← hf, move_density p.mf p.mβ, Measure.map_map p.mj p.mf,
    move_density p.mi hw, Measure.map_map hX p.mi,
    ← withDensity_mul _ p.md (p.mβ.comp p.mf),
    ← withDensity_mul _ p.mα (hw.comp p.mi)]
  have he : (fun x => ENNReal.ofReal |(p.df x).det|) * (p.β ∘ p.f) =ᵐ[ν.restrict p.Ω]
      p.α * (w ∘ p.i) := by
    filter_upwards [ae_restrict_mem p.mΩ] with x hx
    exact p.changeFrame x hx
  rw [withDensity_congr_ae he]
  apply Measure.map_congr
  apply (ae_withDensity_iff (p.mα.mul (hw.comp p.mi))).mpr
  filter_upwards [ae_restrict_mem p.mΩ] with x hx _
  exact p.comm x hx

end Patch

theorem assemble {ι : Type*} {ν : Measure E} [ν.IsAddHaarMeasure]
    {σ : Measure U} {μ : Measure S}
    (hX : Measurable X) (hw : Measurable w) (p : ι → Patch ν X w)
    (τ : Measure U) (hreject : w =ᵐ[τ] 0)
    (hσ : σ = τ + Measure.sum fun k => (p k).source)
    (hμ : μ = Measure.sum fun k => (p k).target) :
    μ = Measure.map X (σ.withDensity w) := by
  rw [hσ, hμ, withDensity_add_measure, withDensity_congr_ae hreject,
    withDensity_zero,zero_add,withDensity_sum, Measure.map_sum hX.aemeasurable]
  exact congrArg Measure.sum (funext fun k => (p k).formula hX hw)

end BoundaryArea.Atlas
