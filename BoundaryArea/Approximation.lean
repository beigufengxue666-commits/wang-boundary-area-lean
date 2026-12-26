import BoundaryArea.Semiconcave

/-!
# 用局部 Hessian 上界和截断场估计构造 Smoothing
梯度与向量场的长度分别用 u 和 v 控制，两个方向的光滑散度取平均。
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace BoundaryArea
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {m : ℕ} {d : S → ℝ}

structure Approximation (μ : Measure S) (m : ℕ) (d : S → ℝ) where
  δ : ℕ → ℝ
  cut : ℕ → S → ℝ
  ann : ℕ → Set S
  U : ℕ → ℕ → S → ℝ
  flux : ℕ → ℕ → S → ℝ
  K : ℕ → ℝ
  A : ℝ
  L : ℝ
  B : ℝ
  pos : ∀ n, 0 < δ n
  shrink : Tendsto δ atTop (𝓝 0)
  cut_unit : ∀ n, ∀ᵐ x ∂μ, cut n x ∈ Icc (0 : ℝ) 1
  exhaust : ∀ᵐ x ∂μ, Tendsto (fun n => cut n x) atTop (𝓝 1)
  nonneg : 0 ≤ A ∧ 0 ≤ L
  volume : ∀ n, μ.real (ann n) ≤ B * δ n ^ m
  measurable : ∀ n, MeasurableSet (ann n)
  smooth_int : ∀ n j, Integrable (U n j) μ
  flux_int : ∀ n j, Integrable (flux n j) μ
  stokes : ∀ n j, (∫ x, U n j x + flux n j x ∂μ) = 0
  support : ∀ n j, ∀ᵐ x ∂μ, x ∉ ann n → flux n j x = 0
  annulus : ∀ n j, ∀ᵐ x ∂μ, x ∈ ann n →
    ∃ u v : ℝ, u ≤ A / δ n ∧ v ≤ L * δ n^2 / δ n^m ∧
      0 ≤ u ∧ 0 ≤ v ∧ |flux n j x| ≤ u*v
  hessian : ∀ n j, ∀ᵐ x ∂μ,
    ∃ u v, U n j x = (u+v)/2 ∧ LocalBound m (K n) u ∧ LocalBound m (K n) v
  regular : ∀ n, ∀ᵐ x ∂μ, Tendsto (fun j => U n j x) atTop (𝓝 (cut n x * d x))

def Approximation.smoothing [IsFiniteMeasure μ] (s : Approximation μ m d) :
    Smoothing μ m d where
  δ := s.δ
  cut := s.cut
  ann := s.ann
  U := s.U
  flux := s.flux
  K := fun n _ => ceiling m (s.K n)
  C := s.A*s.L
  B := s.B
  pos := s.pos
  shrink := s.shrink
  cut_unit := s.cut_unit
  exhaust := s.exhaust
  nonneg := mul_nonneg s.nonneg.1 s.nonneg.2
  volume := s.volume
  measurable := s.measurable
  smooth_int := s.smooth_int
  flux_int := s.flux_int
  stokes := s.stokes
  flux_bound := by
    intro n j
    filter_upwards [s.support n j,s.annulus n j] with x hx h
    by_cases hmem : x ∈ s.ann n
    · rw [indicator_of_mem hmem]
      obtain ⟨u,v,hu,hv,h₁,h₂,h₃⟩ := h hmem
      exact annulus_product m (s.pos n) hu hv h₁ h₂ h₃
    · simp [hmem,hx hmem]
  major_int := fun _ => integrable_const _
  smooth_bound := by
    intro n j
    filter_upwards [s.hessian n j] with x h
    obtain ⟨u,v,he,hu,hv⟩ := h
    exact he.trans_le (local_average hu hv)
  regular := s.regular

end BoundaryArea
