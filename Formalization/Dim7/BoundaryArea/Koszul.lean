import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # 正定度量的一阶导数唯一决定坐标联络
Γ 由降指标的 Koszul 公式和度量的逆直接构造。此文件不要求给定逆或联络。 -/
noncomputable section
open ContinuousLinearMap Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ
abbrev Symbols (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] E

structure Positive (g : Form E) : Prop where
  symm : ∀ u v, g u v = g v u
  pos : ∀ u, u ≠ 0 → 0 < g u u

variable {g : Form E} {d : E →L[ℝ] Form E}

theorem Positive.inject (h : Positive g) : Function.Injective g := by
  intro a b he
  by_contra hn
  have hp := h.pos _ (sub_ne_zero.mpr hn)
  rw [map_sub g,he,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

def rotate (d : E →L[ℝ] Form E) : E →L[ℝ] Form E :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp d.flip

def low (d : E →L[ℝ] Form E) : E →L[ℝ] Form E :=
  (1/2 : ℝ) • (d + d.flip - rotate d)

theorem low_eq (d : E →L[ℝ] Form E) (u v w : E) :
    low d u v w = (1/2 : ℝ)*(d u v w + d v u w - d w u v) := rfl

def symbols (g : Form E) (d : E →L[ℝ] Form E) : Symbols E :=
  ((ContinuousLinearMap.inverse g).postcomp E).comp (low d)

theorem symbols_apply (g : Form E) (d : E →L[ℝ] Form E) (u v : E) :
    symbols g d u v = ContinuousLinearMap.inverse g (low d u v) := rfl

def SymmetricD (d : E →L[ℝ] Form E) : Prop := ∀ x u v, d x u v = d x v u

theorem torsion (g : Form E) (hd : SymmetricD d) (u v : E) :
    symbols g d u v = symbols g d v u := by
  rw [symbols_apply,symbols_apply]
  congr 1
  ext w
  rw [low_eq,low_eq,hd w u v,add_comm (d u v w)]

variable [FiniteDimensional ℝ E]

theorem Positive.equiv (h : Positive g) : ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ),
    g = e.toContinuousLinearMap := by
  have he : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=E) (F':=ℝ)).finrank_eq,
        Module.finrank_linearMap ℝ ℝ,Module.finrank_self,mul_one]
  have hi : Function.Injective g.toLinearMap := h.inject
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨(LinearEquiv.ofBijective g.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem koszul (h : Positive g) (d : E →L[ℝ] Form E) (u v w : E) :
    g (symbols g d u v) w = (1/2 : ℝ)*(d u v w + d v u w - d w u v) := by
  rw [symbols_apply,← low_eq]
  obtain ⟨e,rfl⟩ := h.equiv
  rw [inverse_equiv]
  exact congrArg (fun t : E →L[ℝ] ℝ => t w) (e.apply_symm_apply _)

theorem compatible (h : Positive g) (hd : SymmetricD d) (u v w : E) :
    d u v w = g (symbols g d u v) w + g v (symbols g d u w) := by
  rw [h.symm v,koszul h,koszul h,hd u w v]
  ring

theorem unique_symbols (h : Positive g) (hd : SymmetricD d) (A : E → E → E)
    (ht : ∀ u v, A u v = A v u)
    (hm : ∀ u v w, d u v w = g (A u v) w + g v (A u w)) (u v : E) :
    A u v = symbols g d u v := by
  apply h.inject
  ext w
  rw [koszul h]
  rw [hd w u v,hm u v w,hm v u w,hm w v u,ht v u,ht w v,ht w u,
    h.symm u (A v w)]
  ring

end BoundaryArea.LC
