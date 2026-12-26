import BoundaryArea.SecondVariation

/-! 坐标标架中的曲率矩阵及二阶变分。 -/
noncomputable section
set_option maxHeartbeats 1200000
open Matrix Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

def assemble (e : Fin m → E) (y : Coeff m) := ∑ i, y i • e i

def Ortho (G : Form E) (e : Fin m → E) : Prop :=
  ∀ i j, G (e i) (e j) = if i = j then 1 else 0

def sectionMatrix (g : E → Form E) (x v : E) (e : Fin m → E) : Mat m :=
  fun i j => g x (tensor g x (e j) v v) (e i)

theorem ortho_coordinate {G : Form E} {e : Fin m → E} (h : Ortho G e)
    (y : Coeff m) (i : Fin m) : G (assemble e y) (e i) = y i := by
  unfold Ortho at h
  simp [assemble,map_sum,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,h]

theorem ortho_pair {G : Form E} {e : Fin m → E} (h : Ortho G e) (y z : Coeff m) :
    G (assemble e y) (assemble e z) = y ⬝ᵥ z := by
  unfold dotProduct
  change G (assemble e y) (∑ i, z i • e i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,ortho_coordinate h,smul_eq_mul,mul_comm]

theorem radial_coordinate (g : E → Form E) (x v : E) (e : Fin m → E)
    (y : Coeff m) (i : Fin m) :
    g x (tensor g x (assemble e y) v v) (e i) =
      (sectionMatrix g x v e *ᵥ y) i := by
  simp only [assemble,map_sum,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_smul,smul_eq_mul,mulVec,dotProduct,sectionMatrix]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem radial_pair (g : E → Form E) (x v : E) (e : Fin m → E) (y : Coeff m) :
    g x (tensor g x (assemble e y) v v) (assemble e y) =
      (sectionMatrix g x v e *ᵥ y) ⬝ᵥ y := by
  change g x (tensor g x (assemble e y) v v) (∑ i, y i • e i) = _
  rw [map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,radial_coordinate,smul_eq_mul,mul_comm]

variable [FiniteDimensional ℝ E]

theorem sectionMatrix_symm {g : E → Form E} {x : E} (h : MetricAt g x) (v : E)
    (e : Fin m → E) : (sectionMatrix g x v e)ᵀ = sectionMatrix g x v e := by
  ext i j
  exact h.radial_sym _ _ _

theorem square_second {g : E → Form E} {c : ℝ × ℝ → E} {t L : ℝ}
    (d : Density) (v : Variation m L) (e : Fin m → E) (y z : Coeff m)
    (h : MetricAt g (c (0,t))) (hc : ContDiffAt ℝ 3 c (0,t))
    (hv : ∀ᶠ a in 𝓝 (0:ℝ), d.value a t = (1 + velocitySquare g c (a,t))/2)
    (hz : ∀ᶠ s in 𝓝 t, nabla g c varDir (partialD varDir c) (0,s) = 0)
    (he : Ortho (g (c (0,t))) e)
    (hy : partialD varDir c (0,t) = assemble e y)
    (hd : nabla g c timeDir (partialD varDir c) (0,t) = assemble e z)
    (hk : v.K t = sectionMatrix g (c (0,t)) (partialD timeDir c (0,t)) e) :
    d.second 0 t = v.squareTerm t y z := by
  have ha := second_variation d h hc hv hz
  dsimp only at ha
  rw [hy,hd,ortho_pair he,radial_pair,← hk] at ha
  exact ha

end BoundaryArea.LC
