import BoundaryArea.MetricInterior

/-! 半空间上相对光滑的喷流。用投影到半空间的 Lipschitz 映射得到邻域上的方程。 -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Filter Topology Set
open scoped NNReal ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {S : Set E} {x : E}

def sprayOn (g : E → Form E) (S : Set E) (q : E × E) :=
  (q.2, -gammaOn g S q.1 q.2 q.2)

theorem retract_half (h : E →L[ℝ] ℝ) (w : E) (hw : h w = 1) :
    ∃ (r : E × E → E × E) (K : ℝ≥0), LipschitzWith K r ∧
      (∀ q, 0 ≤ h (r q).1) ∧ ∀ q : E × E, 0 ≤ h q.1 → r q = q := by
  let L := (-h).comp (ContinuousLinearMap.fst ℝ E E)
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (w,(0:E))
  let B := (ContinuousLinearMap.id ℝ (E × E)).coprod (ContinuousLinearMap.id ℝ (E × E))
  have hl := B.lipschitz.comp ((ContinuousLinearMap.id ℝ (E × E)).lipschitz.prodMk
    (T.lipschitz.comp (L.lipschitz.max_const 0)))
  refine ⟨fun q => q + (max (-h q.1) 0) • (w,(0:E)),_,hl,?_,?_⟩
  · intro q
    change 0 ≤ h (q.1 + (max (-h q.1) 0) • w)
    rw [map_add,map_smul,smul_eq_mul,hw,mul_one]
    exact neg_le_iff_add_nonneg'.mp (le_max_left _ _)
  · intro q hq
    dsimp only
    rw [max_eq_right (neg_nonpos.mpr hq),zero_smul,add_zero]

variable [FiniteDimensional ℝ E]

theorem sprayOn_smooth (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (v : E) :
    ContDiffWithinAt ℝ 1 (sprayOn g S) (S ×ˢ univ) (x,v) := by
  have hf : ContDiffWithinAt ℝ 1 (Prod.fst : E × E → E) (S ×ˢ univ) (x,v) :=
    contDiffAt_fst.contDiffWithinAt
  have hv : ContDiffWithinAt ℝ 1 (Prod.snd : E × E → E) (S ×ˢ univ) (x,v) :=
    contDiffAt_snd.contDiffWithinAt
  have ha := (regularOn h p hu hx).comp (x,v) hf (fun _ hq => hq.1)
  exact hv.prodMk ((ha.clm_apply hv).clm_apply hv).neg

theorem extend_spray (h : ContDiffWithinAt ℝ 2 g S x) (p : Positive (g x))
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (v : E) (hs : Convex ℝ S)
    (a : E →L[ℝ] ℝ) (w : E) (hw : a w = 1) (he : S = {z | 0 ≤ a z}) :
    ∃ (f : E × E → E × E) (U : Set (E × E)) (K : ℝ≥0),
      U ∈ 𝓝 (x,v) ∧ LipschitzOnWith K f U ∧
      ∀ q : E × E, q.1 ∈ S → f q = sprayOn g S q := by
  obtain ⟨K,U,hU,hL⟩ := (sprayOn_smooth h p hu hx v).exists_lipschitzOnWith
    (hs.prod (convex_univ))
  obtain ⟨r,B,hr,hm,hf⟩ := retract_half a w hw
  have hh (z : E) : z ∈ S ↔ 0 ≤ a z := by rw [he]; rfl
  have ht : Tendsto r (𝓝 (x,v)) (𝓝[S ×ˢ univ] (x,v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun q => ⟨(hh _).mpr (hm q),mem_univ _⟩⟩
    have H := hr.continuous.continuousAt (x:=(x,v))
    simpa only [hf (x,v) ((hh _).mp hx)] using H.tendsto
  exact ⟨sprayOn g S ∘ r,r ⁻¹' U,_,ht hU,hL.comp hr.lipschitzOnWith (fun _ hq => hq),
    fun q hq => congrArg (sprayOn g S) (hf q ((hh _).mp hq))⟩

end BoundaryArea.LC
