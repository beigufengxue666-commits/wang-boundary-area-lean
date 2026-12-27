import BoundaryArea.TraceBound
import BoundaryArea.DirectionJet

/-! 正则点处的收敛只需一阶与二阶分量收敛。 -/
noncomputable section
open Set Matrix Filter Topology
namespace BoundaryArea
open Radial Weak

theorem Weak.Jet.limit {a : Jet} {z : ℕ → Jet} (hp : 0 < a.b)
    (hb : Tendsto (fun j => (z j).b) atTop (𝓝 a.b))
    (hv : ∀ i, Tendsto (fun j => (z j).V i) atTop (𝓝 (a.V i)))
    (hh : ∀ i k, Tendsto (fun j => (z j).H i k) atTop (𝓝 (a.H i k))) :
    Tendsto (fun j => (z j).div) atTop (𝓝 a.div) := by
  have ht : Tendsto (fun j => (z j).H.trace) atTop (𝓝 a.H.trace) :=
    tendsto_finset_sum _ fun i _ => hh i i
  have hm (i : Fin 3) : Tendsto (fun j => ((z j).H *ᵥ (z j).V) i) atTop
      (𝓝 ((a.H *ᵥ a.V) i)) := by
    simp only [mulVec,dotProduct]
    exact tendsto_finset_sum _ fun k _ => (hh i k).mul (hv k)
  have hd : Tendsto (fun j => (z j).V ⬝ᵥ ((z j).H *ᵥ (z j).V)) atTop
      (𝓝 (a.V ⬝ᵥ (a.H *ᵥ a.V))) := by
    simp only [dotProduct]
    exact tendsto_finset_sum _ fun i _ => (hv i).mul (hm i)
  unfold Jet.div
  exact ((tendsto_const_nhds.div (hb.const_mul 2) (by positivity)).mul ht).add
    ((tendsto_const_nhds.div ((hb.pow 3).const_mul 2) (by positivity)).mul hd)

namespace Radial.DirectionJet
variable {L b d : ℝ} {C : Mat 3} {v : Variation 3 L} (q : DirectionJet v C b d)

def intrinsic : Jet where
  b := b
  V := q.V
  H := q.Aᵀ * (v.V L * q.Z) - b • C
  unit := q.unit

theorem intrinsic_div (hb : 0 < b) : q.intrinsic.div = d := by
  refine Eq.trans ?_ (q.divergence hb).symm
  have hm : q.V ⬝ᵥ ((q.Aᵀ * (v.V L * q.Z)) *ᵥ q.V) =
      -b * (q.V ⬝ᵥ ((v.V L * q.Z)ᵀ *ᵥ q.u)) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,q.radial,smul_dotProduct,
      smul_eq_mul,dotProduct_mulVec q.V,vecMul_transpose,dotProduct_comm q.u]
  have he : q.V ⬝ᵥ (q.intrinsic.H *ᵥ q.V) =
      -b * (q.V ⬝ᵥ ((v.V L * q.Z)ᵀ *ᵥ q.u + C *ᵥ q.V)) := by
    change q.V ⬝ᵥ ((q.Aᵀ * (v.V L * q.Z) - b • C) *ᵥ q.V) = _
    rw [sub_mulVec,dotProduct_sub,hm,smul_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_add]
    ring
  unfold Jet.div
  rw [show q.intrinsic.V = q.V by rfl,he]
  dsimp only [intrinsic]
  field_simp
  ring

end Radial.DirectionJet
end BoundaryArea
