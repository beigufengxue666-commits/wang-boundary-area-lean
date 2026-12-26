import BoundaryArea.JetLimit
import BoundaryArea.LocalBounds
import BoundaryArea.Parametrization

/-! # 允许有限个局部磨光函数参与同一正则点的计算
输入只指定在该点由哪些坐标分量计算梯度和 Hessian。组合映射可包含分割函数、
标架和 Christoffel 符号。由卷积交换导数和有限乘积拓扑证明散度极限。 -/
noncomputable section
open Filter Topology MeasureTheory Function
namespace BoundaryArea.Weak
open Intrinsic
abbrev ScalarJet := ℝ × (Space 3 →L[ℝ] ℝ) × (Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ)

def scalarJet (f : Space 3 → ℝ) (x : Space 3) : ScalarJet :=
  (f x,fderiv ℝ f x,fderiv ℝ (fderiv ℝ f) x)

theorem jet_tendsto {f g : Space 3 → ℝ} {x : Space 3} (hf : Continuous f)
    (he : f =ᶠ[𝓝 x] g) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    Tendsto (fun j => scalarJet (smooth volume f j) x) atTop (𝓝 (scalarJet f x)) := by
  obtain ⟨h₁,h₂⟩ := smooth_at_regular volume he hg hc
  exact (smooth_tendsto volume hf x).prodMk_nhds (h₁.prodMk_nhds h₂)

structure Assembly (J : ℕ → Jet) (a : Jet) where
  n : ℕ
  f : Fin n → Space 3 → ℝ
  x : Fin n → Space 3
  continuous : ∀ i, Continuous (f i)
  regular : ∀ i, ∃ g : Space 3 → ℝ, f i =ᶠ[𝓝 (x i)] g ∧ ContDiff ℝ 2 g ∧ HasCompactSupport g
  T : (Fin n → ScalarJet) → Jet
  atPoint : T (fun i => scalarJet (f i) (x i)) = a
  computed : ∀ᶠ j in atTop, J j = T (fun i => scalarJet (smooth volume (f i) j) (x i))
  cb : ContinuousAt (fun z => (T z).b) (fun i => scalarJet (f i) (x i))
  cv : ∀ k, ContinuousAt (fun z => (T z).V k) (fun i => scalarJet (f i) (x i))
  ch : ∀ k l, ContinuousAt (fun z => (T z).H k l) (fun i => scalarJet (f i) (x i))

theorem Assembly.limit {J : ℕ → Jet} {a : Jet} (s : Assembly J a) (hp : 0 < a.b) :
    Tendsto (fun j => (J j).div) atTop (𝓝 a.div) := by
  let u := fun j i => scalarJet (smooth volume (s.f i) j) (s.x i)
  let v := fun i => scalarJet (s.f i) (s.x i)
  have ht : Tendsto u atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    obtain ⟨g,he,hg,hc⟩ := s.regular i
    exact jet_tendsto (s.continuous i) he hg hc
  have ha : s.T v = a := s.atPoint
  have hJ : J =ᶠ[atTop] fun j => s.T (u j) := s.computed
  have he : Tendsto (fun j => (s.T (u j)).div) atTop (𝓝 (s.T v).div) :=
    Jet.limit (a:=s.T v) (z:=fun j => s.T (u j)) (by rwa [ha])
      (s.cb.tendsto.comp ht) (fun k => (s.cv k).tendsto.comp ht)
      (fun k l => (s.ch k l).tendsto.comp ht)
  rw [ha] at he
  exact he.congr' (hJ.symm.mono fun _ hh => congrArg Jet.div hh)

end BoundaryArea.Weak
