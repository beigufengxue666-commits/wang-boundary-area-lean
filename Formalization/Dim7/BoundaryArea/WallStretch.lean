import BoundaryArea.GeoSpray

/-! 半空间外的有限反射延拓。a 是法向伸缩因子，w 是外推系数。 -/
noncomputable section
set_option maxHeartbeats 1900000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC.Wall
variable {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E →L[ℝ] ℝ} {b : E} {x : E} {a w : ι → ℝ} {f : E → F}

def pos (h : E →L[ℝ] ℝ) := {y | 0 ≤ h y}
def neg (h : E →L[ℝ] ℝ) := {y | h y ≤ 0}

def stretch (h : E →L[ℝ] ℝ) (b : E) (r : ℝ) :=
  (ContinuousLinearMap.id ℝ E - h.smulRight b) + r • h.smulRight b

def prolong (h : E →L[ℝ] ℝ) (b : E) (a w : ι → ℝ) (f : E → F) (x : E) :=
  if 0 ≤ h x then f x else ∑ i, w i • f (stretch h b (a i) x)

def Moments (a w : ι → ℝ) (n : ℕ) : Prop := ∀ k : ℕ, k ≤ n → ∑ i, w i * a i ^ k = 1

theorem Moments.total {n : ℕ} (H : Moments a w n) : ∑ i, w i = 1 := by
  simpa using H 0 (Nat.zero_le n)

theorem Moments.lower {n : ℕ} (H : Moments a w (n+1)) : Moments a w n :=
  fun k hk => H k (Nat.le_succ_of_le hk)

theorem Moments.shift {n : ℕ} (H : Moments a w (n+1)) :
    Moments a (fun i => w i * a i) n := by
  intro k hk
  simpa only [pow_succ',mul_assoc] using H (k+1) (Nat.succ_le_succ hk)

theorem both (h : E →L[ℝ] ℝ) : pos h ∪ neg h = univ := by
  ext y
  exact iff_of_true (le_total 0 (h y)) (mem_univ _)

theorem stretch_zero (hx : h x = 0) (b : E) (r : ℝ) : stretch h b r x = x := by
  simp [stretch,hx]

theorem stretch_maps (hb : h b = 1) {r : ℝ} (hr : r ≤ 0) :
    MapsTo (stretch h b r) (neg h) (pos h) := by
  intro y hy
  change 0 ≤ h (stretch h b r y)
  simpa [stretch,hb] using mul_nonneg_of_nonpos_of_nonpos hr (show h y ≤ 0 from hy)

theorem inside (b : E) (a w : ι → ℝ) (f : E → F) (hx : x ∈ pos h) :
    prolong h b a w f x = f x := if_pos hx

theorem outside {n : ℕ} (hw : Moments a w n) (b : E) (f : E → F) (hx : x ∈ neg h) :
    prolong h b a w f x = ∑ i, w i • f (stretch h b (a i) x) := by
  by_cases hp : 0 ≤ h x
  · have hz := le_antisymm (show h x ≤ 0 from hx) hp
    simp only [prolong,if_pos hp,stretch_zero hz,← Finset.sum_smul,hw.total,one_smul]
  · exact if_neg hp

end BoundaryArea.LC.Wall
