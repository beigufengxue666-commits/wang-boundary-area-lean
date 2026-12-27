import BoundaryArea.ChordCurvature

/-! 闭区间上的原函数、C¹ 延拓和线性初值问题的整体解。 -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

theorem primitive_Icc {f v : ℝ → ℝ} (hc : Continuous v)
    (hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt f (v t) (Icc 0 L) t) :
    ∃ g : ℝ → ℝ, (∀ t, HasDerivAt g (v t) t) ∧ EqOn g f (Icc 0 L) := by
  let g := fun t => f 0 + ∫ s in (0:ℝ)..t, v s
  have hg (t) : HasDerivAt g (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f 0)
  refine ⟨g,hg,?_⟩
  have h₀ : g 0 = f 0 := by simp [g]
  have hh : ContinuousOn (fun s => g s - f s) (Icc 0 L) := fun s hs =>
    (hg s).continuousAt.continuousWithinAt.sub (hd s hs).continuousWithinAt
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · exact h ▸ h₀
  have hu : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u => g u - f u) 0 s := by
    intro s hs
    have hm := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2 hs
    simpa only [sub_self] using (hg s).fun_sub
      ((hd s (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2))
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (hh.mono (Icc_subset_Icc le_rfl ht.2)) hu
  have he' := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne'
  simp only [h₀,sub_self,sub_zero] at he'
  exact sub_eq_zero.mp he'

theorem extend_Icc {f : ℝ → ℝ} (hl : 0 < L) (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (Icc 0 L) := by
  let d := derivWithin f (Icc 0 L)
  let p := fun t => max 0 (min t L)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hc : Continuous (d ∘ p) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl).comp_continuous hp
      (fun _ => ⟨le_max_left _ _,max_le hl.le (min_le_right _ _)⟩)
  obtain ⟨g,hg,he⟩ := primitive_Icc (L:=L) (f:=f) hc (by
    intro t ht
    have ht' : p t = t := by simp only [p,min_eq_left ht.2,max_eq_right ht.1]
    rw [Function.comp_apply,ht']
    exact (hf.differentiableOn le_rfl t ht).hasDerivWithinAt)
  refine ⟨g,contDiff_one_iff_deriv.mpr ⟨fun t => (hg t).differentiableAt,?_⟩,he⟩
  rw [show deriv g = d ∘ p from funext fun t => (hg t).deriv]
  exact hc
end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 190000
open Manifold Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace BoundaryArea.LC
open Intrinsic

open Radial Matrix MeasureTheory
variable {m : ℕ} {L : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem linear_on_Icc {A : ℝ → E →L[ℝ] E} (hl : 0 < L)
    (ha : ContDiff ℝ 1 A) (w : E) :
    ∃ X : ℝ → E, X 0 = w ∧ ∀ s ∈ Icc 0 L, HasDerivAt X (A s (X s)) s := by
  have h (t : ℝ) (_ : t ∈ Icc 0 L) := propagator_local (ha.contDiffAt (x:=t))
  let R := fun t => ∃ X : ℝ → E, X 0 = w ∧
    ∀ s ∈ Icc 0 t, HasDerivAt X (A s (X s)) s
  have h₀ : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  have hr : R 0 := by
    obtain ⟨U,hU,h'⟩ := h 0 h₀
    obtain ⟨X,hX,hp⟩ := h' 0 (mem_of_mem_nhds hU) w
    refine ⟨X,hX,fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact hp _ (mem_of_mem_nhds hU)
  have hg : ∀ t ∈ Icc 0 L, ∀ᶠ s in 𝓝[Icc 0 L] t, R t ↔ R s := by
    intro t ht
    obtain ⟨U,hU,h'⟩ := h t ht
    obtain ⟨r,hR,hb⟩ := Metric.mem_nhds_iff.mp hU
    let V := ball t r ∩ Icc 0 L
    have hv : V.OrdConnected := ((convex_ball t r).inter (convex_Icc 0 L)).ordConnected
    have hv' : V ⊆ U := fun _ ha => hb ha.1
    have hstep : ∀ a ∈ V, ∀ b ∈ V, R a → R b := by
      rintro a ha b hb' ⟨X,hX,hx⟩
      obtain ⟨Y,he,hy⟩ := h' a (hv' ha) (X a)
      let Z := fun s => if s ≤ a then X s else Y s
      refine ⟨Z,by simp only [Z,if_pos ha.2.1,hX],?_⟩
      intro s hs
      rcases lt_trichotomy s a with lt|eq|gt
      · have he' : Z =ᶠ[𝓝 s] X := by
          filter_upwards [gt_mem_nhds lt] with u hu
          exact if_pos (le_of_lt (show u < a from hu))
        rw [he'.eq_of_nhds]
        exact (hx s ⟨hs.1,lt.le⟩).congr_of_eventuallyEq he'
      · subst s
        have hae : Z a = X a := if_pos le_rfl
        rw [hae]
        have h₁ : HasDerivWithinAt Z (A a (X a)) (Iic a) a :=
          (hx a ⟨hs.1,le_rfl⟩).hasDerivWithinAt.congr (fun _ hu => if_pos hu) hae
        have h₂ : HasDerivWithinAt Z (A a (X a)) (Ici a) a := by
          rw [← he]
          refine (hy a (hv' ha)).hasDerivWithinAt.congr (fun u hu => ?_) (hae.trans he.symm)
          rcases (show a ≤ u from hu).eq_or_lt with rfl|hu
          · exact hae.trans he.symm
          · exact if_neg hu.not_ge
        exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      · have he' : Z =ᶠ[𝓝 s] Y := by
          filter_upwards [lt_mem_nhds gt] with u hu
          exact if_neg (not_le.mpr (show a < u from hu))
        rw [he'.eq_of_nhds]
        exact (hy s (hv' (hv.out ha hb' ⟨gt.le,hs.2⟩))).congr_of_eventuallyEq he'
    have ht' : t ∈ V := ⟨mem_ball_self hR,ht⟩
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hR)] with s hs
    exact ⟨hstep t ht' s ⟨hs.2,hs.1⟩,hstep s ⟨hs.2,hs.1⟩ t ht'⟩
  exact (isPreconnected_Icc.induction₂ (fun a b => R a ↔ R b) hg
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    h₀ (right_mem_Icc.mpr hl.le)).mp hr
end BoundaryArea.LC
end
