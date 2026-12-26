import BoundaryArea.Fan
import BoundaryArea.Double

/-!
# 从角积分取等到闭球等距
这里列出把抽象正则射线与指数映射对应时需要验证的事实。
只在 J≠0 的正则射线上要求 Jacobi 公式，不把全体内向射线的结论作为假设。
-/
noncomputable section
open MeasureTheory Set Filter Metric Topology Matrix
namespace BoundaryArea.Rigidity
open Radial Two

variable {E Y S U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure S} {σ : Measure U} {m : ℕ} {t b : S × S → ℝ} {a : U → ℝ}
    {r : Rays (μ.prod σ) (μ.prod μ) m t b}

/-- 角分布的支撑覆盖内向单位方向。 -/
def Supports (σ : Measure U) (dir : U → E) (c : E) : Prop :=
  ∀ θ : E, ‖θ‖ = 1 → 0 < inner ℝ θ c → ∀ ε : ℝ, 0 < ε →
    0 < σ {u | dist θ (dir u) < ε}

/-- 正则射线对应。K 为拉回内积与欧氏内积一致的向量集合。
    分离径向分量后，角向部分在平行正交标架中用 Aᵀ A 表示。 -/
structure Corresponds (f : Fan E Y) (r : Rays (μ.prod σ) (μ.prod μ) m t b)
    (p : S) (a : U → ℝ) (dir : U → E) : Prop where
  support : Supports σ dir f.c
  chart : f.Charts
  measured : ∀ᵐ u ∂σ, r.J (p,u) ≠ 0 →
    a u = inner ℝ (dir u) f.c ∧
    f.F ((2*t (r.X (p,u))) • dir u) ∉ f.O ∧
    ∃ H : Frame m (2*t (r.X (p,u))), H.RicNonneg ∧
      r.J (p,u) = (H.jac (2*t (r.X (p,u)))).det ∧
      ∀ s ∈ Icc 0 (2*t (r.X (p,u))), s • dir u ∈ f.D ∧
        (s • dir u ∈ f.K ↔ (H.A s)ᵀ * H.A s = 1)

theorem Corresponds.complete {p : S} {dir : U → E} {f : Fan E Y}
    (l : Corresponds f r p a dir)
    (h : ∀ᵐ u ∂σ, r.Full (p,u) ∧ t (r.X (p,u)) = a u) : f.CompleteRays := by
  have hall : ∀ᵐ u ∂σ, f.Good (dir u) := by
    filter_upwards [h, l.measured] with u hu hm
    obtain ⟨full,he⟩ := hu
    have ht := full.1
    have hl : 0 < 2*t (r.X (p,u)) := by positivity
    have hJ := full.2.2.2.1
    have hn : r.J (p,u) ≠ 0 := hJ.symm ▸ (pow_pos hl m).ne'
    obtain ⟨ha,hend,H,hr,hj,hh⟩ := hm hn
    have hd : H.density (2*t (r.X (p,u))) = 1 := by
      rw [H.jac_det] at hj
      apply mul_left_cancel₀ (pow_pos hl m).ne'
      rw [mul_one,← hj,hJ]
    have heq : tip f.c (dir u) = (2*t (r.X (p,u))) • dir u := by rw [tip,← ha,← he]
    unfold Fan.Good
    rw [heq]
    refine ⟨hend, ?_⟩
    intro w hw
    have hs : w*(2*t (r.X (p,u))) ∈ Icc 0 (2*t (r.X (p,u))) :=
      ⟨mul_nonneg hw.1 hl.le, mul_le_of_le_one_left hl.le hw.2⟩
    rw [smul_smul]
    refine ⟨(hh _ hs).1, (hh _ hs).2.mpr ?_⟩
    rw [H.matrix_rigid hr hd hs, Matrix.transpose_one, one_mul]
  intro θ hθ hi
  by_contra hn
  have hopen := f.good_closed.isOpen_compl
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hopen θ hn
  have hz : σ {u | dist θ (dir u) < ε} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hall)
    intro u hu hg
    exact hsub (show dir u ∈ ball θ ε by rw [mem_ball,dist_comm]; exact hu) hg
  exact (l.support θ hθ hi ε hε).ne' hz

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y]

/-- 两个面积都按同一常数乘 m 维 Hausdorff 测度定义。 -/
structure Areas (μ : Measure S) (m : ℕ) (O : Set Y) (c : E) (ω : ℝ) : Prop where
  common : ∃ d : ℝ, 0 < d ∧ μ.real univ = d * (μH[(m:ℝ)] Oᶜ).toReal ∧
    ω = d * (μH[(m:ℝ)] (sphere c 1)).toReal

omit [InnerProductSpace ℝ E] in
theorem Areas.converse {O : Set Y} {c : E} {ω : ℝ} (data : Areas μ m O c ω)
    (h : Round O c) : μ.real univ = ω := by
  obtain ⟨d,_,h₁,h₂⟩ := data.common
  rw [h₁,h₂,h.hausdorff m]

/-- 从乘积积分的等号选一个合适极点。 -/
theorem pair_rigidity [ProperSpace E] {C : S → Mat m} {γ δ ω : ℝ} {O : Set Y} {c : E}
    (hA : 0 < μ.real univ) (result : PairResult r C a γ δ ω)
    (areas : Areas μ m O c ω)
    (links : ∀ᵐ p ∂μ, ∃ (f : Fan E Y) (dir : U → E),
      f.O = O ∧ f.c = c ∧ Corresponds f r p a dir) :
    μ.real univ ≤ ω ∧ (μ.real univ = ω ↔ Round O c) := by
  refine ⟨result.2.2.1, ?_,areas.converse⟩
  intro he
  have hall := (result.2.2.2 he).2
  haveI : NeZero μ := ⟨by intro h; rw [h] at hA; simp at hA⟩
  obtain ⟨p,hp,f,dir,ho,heq,l⟩ := (hall.and links).exists
  have hc := l.complete (hp.mono fun _ hu => ⟨hu.1,hu.2.2.1⟩)
  rw [← ho,← heq]
  exact f.round hc l.chart

end BoundaryArea.Rigidity
