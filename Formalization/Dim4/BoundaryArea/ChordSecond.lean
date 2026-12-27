import BoundaryArea.PatchAction

/-! 闭弦上有限段扰动能量和的二阶变分公式，包括折点处的极化恒等式。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
variable {a b : ℝ}

variable (d : ChordJacobi γ L) (X : Radial.Field 3)

/-- 有限段的能量和。分点不要求两侧由同一张坐标图给出。 -/
inductive Chain : ℝ → ℝ → (ℝ → ℝ) → Prop where
  | piece {l r} (ha : 0 ≤ l) (h : l ≤ r) (hb : r ≤ L) (P : Patch γ l r) :
      Chain l r (d.cost P X)
  | append {l s r F G} (ha : 0 ≤ l) (h₁ : l ≤ s) (h₂ : s ≤ r) (hb : r ≤ L)
      (f : Chain l s F) (g : Chain s r G) : Chain l r (fun x => F x + G x)

variable [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

theorem chain_exists (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∃ F, d.Chain X a b F := by
  let R := fun t => ∀ r ∈ Icc a t, ∃ F, d.Chain X a r F
  have hs := Icc_subset_Icc ha hb
  have h₀ := left_mem_Icc.mpr hab
  have hr : R a := by
    obtain ⟨U,hU,h⟩ := d.local_patch (hs h₀)
    obtain ⟨P⟩ := h a a (by simpa using And.intro (mem_of_mem_nhds hU) (hs h₀))
    intro r h'
    rw [le_antisymm h'.2 h'.1]
    exact ⟨_,Chain.piece ha le_rfl (hab.trans hb) P⟩
  have hg : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, R t ↔ R s := by
    intro t ht
    obtain ⟨U,hU,h⟩ := d.local_patch (hs ht)
    obtain ⟨r,hR,hb'⟩ := Metric.mem_nhds_iff.mp hU
    let V := ball t r ∩ Icc a b
    have hv : V.OrdConnected := ((convex_ball t r).inter (convex_Icc a b)).ordConnected
    have hstep : ∀ u ∈ V, ∀ v ∈ V, R u → R v := by
      intro u hu v hv' h' w hw
      rcases le_total w u with le|le
      · exact h' w ⟨hw.1,le⟩
      obtain ⟨F,hF⟩ := h' u ⟨hu.2.1,le_rfl⟩
      obtain ⟨P⟩ := h u w (by
        intro s hsw
        have hx := hv.out hu hv' (show s ∈ Icc u v from ⟨hsw.1,hsw.2.trans hw.2⟩)
        exact ⟨hb' hx.1,hs hx.2⟩)
      have hw' := hw.2.trans (hv'.2.2.trans hb)
      exact ⟨_,Chain.append ha hu.2.1 le hw' hF (Chain.piece (ha.trans hu.2.1) le hw' P)⟩
    have ht' : t ∈ V := ⟨mem_ball_self hR,ht⟩
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hR)] with s h'
    exact ⟨hstep t ht' s ⟨h'.2,h'.1⟩,hstep s ⟨h'.2,h'.1⟩ t ht'⟩
  exact (isPreconnected_Icc.induction₂ (fun u v => R u ↔ R v) hg
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    h₀ (right_mem_Icc.mpr hab)).mp hr b (right_mem_Icc.mpr hab)

end ChordJacobi
end BoundaryArea.Four
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance chainMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b : ℝ} (P : Patch γ a b) (X : Radial.Field 3)

theorem Chain.second (hc : (height4.boundaryForm M).lower 1)
    {F : ℝ → ℝ} (h : d.Chain X a b F) :
    HasActionJet F (b-a) (d.v.index a b X X) := by
  induction h with
  | piece ha h hb P => exact d.cost_jet P X hc ha h hb
  | @append l s r F G ha h₁ h₂ hb _ _ hf hg =>
    have e : d.v.index l s X X + d.v.index s r X X = d.v.index l r X X :=
      intervalIntegral.integral_add_adjacent_intervals
        (d.v.term_integrable ha h₁ (h₂.trans hb) X X)
        (d.v.term_integrable (ha.trans h₁) h₂ hb X X)
    have hh := hf.add hg
    rw [e,show s-l+(r-s) = r-l by ring] at hh
    exact hh

end ChordJacobi
end BoundaryArea.Four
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

def leftTest (X Y : Radial.Field m) (q : ℝ) : Radial.Field m where
  y := fun s => X.y s + q • Y.y s
  dy := fun s => X.dy s + q • Y.dy s
  diff s := (X.diff s).add ((Y.diff s).const_smul q)
  cont := X.cont.add (Y.cont.const_smul q)

def rightTest (Y : Radial.Field m) (q : ℝ) : Radial.Field m where
  y := fun s => q • Y.y s
  dy := fun s => q • Y.dy s
  diff s := (Y.diff s).const_smul q
  cont := Y.cont.const_smul q

theorem broken_jet {F G : ℝ → ℝ} {s : ℝ} (v : Variation m L)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field m) (q : ℝ)
    (hf : HasActionJet F (s-0) (v.index 0 s (leftTest X Y q) (leftTest X Y q)))
    (hg : HasActionJet G (L-s) (v.index s L (rightTest Y q) (rightTest Y q))) :
    HasActionJet (fun r => F r + G r) L
      (v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y) := by
  have he : v.index 0 s (leftTest X Y q) (leftTest X Y q) +
      v.index s L (rightTest Y q) (rightTest Y q) =
      v.index 0 s X X + 2*q*v.index 0 s X Y + q^2*v.index 0 L Y Y :=
    v.expansion (d:=v.term (leftTest X Y q) (leftTest X Y q))
      (e:=v.term (rightTest Y q) (rightTest Y q)) hs X Y q (fun _ _ => rfl) (fun _ _ => rfl)
  have h := hf.add hg
  rw [he,show s-0+(L-s) = L by ring] at h
  exact h

end BoundaryArea.LC
end

noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold NNReal ENNReal
open MeasureTheory
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

variable {γ : ℝ → M} {L t : ℝ}

namespace ChordJacobi
local instance closedMetricTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)
variable (d : ChordJacobi γ L) {p : M} {g : Space 4 → Form (Space 4)}

variable {a b s : ℝ}

theorem second_integral (hc : (height4.boundaryForm M).lower 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (X : Radial.Field 3) :
    ∃ F, d.Chain X a b F ∧ HasActionJet F (b-a) (d.v.index a b X X) := by
  obtain ⟨F,h⟩ := d.chain_exists X ha hab hb
  exact ⟨F,h,Chain.second d X hc h⟩

theorem second_broken (hc : (height4.boundaryForm M).lower 1)
    (hs : s ∈ Ioo 0 L) (X Y : Radial.Field 3) (q : ℝ) :
    ∃ F G, d.Chain (leftTest X Y q) 0 s F ∧ d.Chain (rightTest Y q) s L G ∧
      HasActionJet (fun r => F r + G r) L
        (d.v.index 0 s X X + 2*q*d.v.index 0 s X Y + q^2*d.v.index 0 L Y Y) := by
  obtain ⟨F,hF,hf⟩ := d.second_integral hc le_rfl hs.1.le hs.2.le (leftTest X Y q)
  obtain ⟨G,hG,hg⟩ := d.second_integral hc hs.1.le hs.2.le le_rfl (rightTest Y q)
  exact ⟨F,G,hF,hG,broken_jet d.v hs X Y q hf hg⟩

end ChordJacobi
end BoundaryArea.Four
end
