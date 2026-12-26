import BoundaryArea.Koszul
import Mathlib.Tactic.Abel

/-! # 曲率张量及其坐标表达
R(u,v)w = ∇u∇v w − ∇v∇u w − ∇[u,v] w。u 是横向变分，v 是测地线速度。 -/
noncomputable section
set_option synthInstance.maxSize 4096
open ContinuousLinearMap
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Three (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Symbols E

def curvatureForm (A : Symbols E) (B : Three E) : Three E :=
  let P := (compL ℝ E E E).comp A
  let Q := P.flip.comp A
  (B + Q.flip) - (B + Q.flip).flip

theorem curvature_eq (A : Symbols E) (B : Three E) (u v w : E) :
    curvatureForm A B u v w =
      B u v w + A u (A v w) - (B v u w + A v (A u w)) := rfl

theorem alternate (A : Symbols E) (B : Three E) (u v w : E) :
    curvatureForm A B u v w = -curvatureForm A B v u w := by
  rw [curvature_eq,curvature_eq,neg_sub]

theorem equal_slots (A : Symbols E) (B : Three E) (u w : E) :
    curvatureForm A B u u w = 0 := by rw [curvature_eq,sub_self]

theorem cycle (A : Symbols E) (B : Three E)
    (ha : ∀ u v, A u v = A v u) (hb : ∀ u v w, B u v w = B u w v) (u v w : E) :
    curvatureForm A B u v w + curvatureForm A B v w u + curvatureForm A B w u v = 0 := by
  simp only [curvature_eq]
  rw [hb u v w,hb v u w,hb w v u,ha v w,ha u w,ha v u]
  abel

def along (A : Symbols E) (u w dw : E) := dw + A u w

def secondAlong (A : Symbols E) (B : Three E) (u v w duv duw dvw duvw : E) :=
  along A u (along A v w dvw) (duvw + (B u v w + A duv w + A v duw))

theorem commute (A : Symbols E) (B : Three E) (u v w duv duw dvw duvw : E) :
    secondAlong A B u v w duv duw dvw duvw -
      secondAlong A B v u w duv dvw duw duvw = curvatureForm A B u v w := by
  simp only [secondAlong,along,curvature_eq,map_add]
  abel

theorem symmetric_radial (A : Symbols E) (B : Three E) (g : Form E)
    (hg : Positive g) (ha : ∀ u v, A u v = A v u)
    (hb : ∀ u v w, B u v w = B u w v)
    (hs : ∀ u v w z, g (curvatureForm A B u v w) z + g w (curvatureForm A B u v z) = 0)
    (u v w : E) : g (curvatureForm A B u v v) w = g (curvatureForm A B w v v) u := by
  have h₁ := hs u v v w
  have h₂ := hs w v v u
  have h₃ := hs w u v v
  rw [hg.symm v] at h₃
  have h₄ := congrArg (fun z : E => g v z) (cycle A B ha hb u v w)
  simp only [map_add,map_zero] at h₄
  rw [alternate A B v w u,map_neg,hg.symm v (curvatureForm A B w u v)] at h₄
  linarith only [h₁,h₂,h₃,h₄]

end BoundaryArea.LC
