import BoundaryArea.Atlas
import BoundaryArea.Exit

/-!
# 从坐标图和两个正交分解构造 Rays
本模块不要求角积分不等式，也不直接假定端点映射的测度换元恒等式。
-/
noncomputable section
open MeasureTheory Filter Matrix
open scoped ENNReal
namespace BoundaryArea.Atlas
open Radial
variable {S U ι E : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    {σ : Measure U} {μ : Measure S} {m : ℕ} {t b : S → ℝ}

/-- D 在舍弃的方向取零，正则方向取正交标架中的端点微分。 -/
structure ExitAtlas (ν : Measure E) (ι : Type*) (σ : Measure U) (μ : Measure S)
    (m : ℕ) (t b : S → ℝ) where
  X : U → S
  J : U → ℝ
  D : U → Mat m
  mt : Measurable t
  mb : Measurable b
  mx : Measurable X
  mj : Measurable J
  md : Measurable fun u => |(D u).det|
  regular : ∀ᵐ u ∂σ, (J u = 0 ∧ (D u).det = 0) ∨
    RegularExit m (t (X u)) (b (X u)) (J u) (D u)
  patches : ι → Patch ν X (fun u => ENNReal.ofReal |(D u).det|)
  unused : Measure U
  rejected : ∀ᵐ u ∂unused, (D u).det = 0
  source : σ = unused + Measure.sum fun k => (patches k).source
  target : μ = Measure.sum fun k => (patches k).target

namespace ExitAtlas
variable (e : ExitAtlas ν ι σ μ m t b)

theorem formula :
    μ = Measure.map e.X (σ.withDensity (areaWeight e.X e.J b)) := by
  have he : (fun u => ENNReal.ofReal |(e.D u).det|) =ᵐ[σ] areaWeight e.X e.J b := by
    filter_upwards [e.regular] with u hu
    unfold areaWeight
    rcases hu with ⟨hj,hd⟩|h
    · simp [hj,hd]
    · rw [h.det]
  rw [← withDensity_congr_ae he]
  refine assemble e.mx e.md.ennreal_ofReal e.patches e.unused ?_ e.source e.target
  filter_upwards [e.rejected] with u hu
  simp [hu]

def rays : Rays σ μ m t b where
  X := e.X
  J := e.J
  mt := e.mt
  mb := e.mb
  mx := e.mx
  mj := e.mj
  areaFormula := e.formula
  rays := by
    filter_upwards [e.regular] with u hu
    rcases hu with h|⟨ht,hb,hb1,F,hr,hj,_⟩
    · exact Or.inl h.1
    · exact Or.inr ⟨ht,hb,hb1,F,hr,hj⟩

end ExitAtlas
end BoundaryArea.Atlas
