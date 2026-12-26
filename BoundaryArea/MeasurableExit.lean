import BoundaryArea.BoundaryExit

/-! 用距离极点至少为正数的闭图证明边界端点映射的 Borel 可测性。 -/
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance exitTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}


variable [CompactSpace M]

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem closed_hits {A : Set ((I4).boundary M)} (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε) :
    IsClosed {θ : Dir | ∃ x ∈ A, ε ≤ dist (p:M) (x:M) ∧ Hits F θ x} := by
  haveI : CompactSpace ((I4).boundary M) := by
    have hc : IsClosed ((I4).boundary M) := by
      rw [← ModelWithCorners.compl_interior]
      exact (open_inside I4 M).isClosed_compl
    exact isCompact_iff_compactSpace.mp hc.isCompact
  let S := Dir × (I4).boundary M
  let l := fun z : S => dist (p:M) (z.2:M)
  let B := fun z : S => l z • (z.1:Space 4)
  have hy : Continuous (fun z : S => (z.2:M)) := continuous_subtype_val.comp continuous_snd
  have hl : Continuous l := continuous_const.dist hy
  have hb : Continuous B := hl.smul (continuous_subtype_val.comp continuous_fst)
  let T := B ⁻¹' F.D
  have ht : ContinuousOn (fun z : S => F.F (B z)) T :=
    (F.cont.mono inter_subset_left).comp hb.continuousOn (mapsTo_preimage _ _)
  let U := T ∩ (fun z : S => dist (F.F (B z)) (z.2:M)) ⁻¹' {0}
  have hu : IsClosed U := (continuous_dist.comp_continuousOn (ht.prodMk hy.continuousOn))
    |>.preimage_isClosed_of_isClosed (F.closed_D.preimage hb) isClosed_singleton
  let V := (Prod.snd ⁻¹' A) ∩ {z : S | ε ≤ l z} ∩ U
  have hv : IsClosed V :=
    ((hA.preimage continuous_snd).inter (isClosed_le continuous_const hl)).inter hu
  suffices he : {θ : Dir | ∃ x ∈ A, ε ≤ dist (p:M) (x:M) ∧ Hits F θ x} = Prod.fst '' V by
    rw [he]; exact isClosedMap_fst_of_compactSpace _ hv
  ext θ
  constructor
  · rintro ⟨x,hx,h₁,h₂⟩
    exact ⟨(θ,x),⟨⟨hx,h₁⟩,h₂.2.1,dist_eq_zero.mpr h₂.2.2⟩,rfl⟩
  · rintro ⟨⟨u,x⟩,⟨⟨hx,h₁⟩,h₂,h₃⟩,he⟩
    change u = θ at he
    subst u
    exact ⟨x,hx,h₁,hε.trans_le h₁,h₂,dist_eq_zero.mp h₃⟩

omit [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]
    [IsRiemannianManifold I4 M] [RiemannianBundle (fun y : M => TangentSpace I4 y)] in
theorem measurable_hits {A : Set ((I4).boundary M)} (hA : IsClosed A) :
    MeasurableSet {θ : Dir | ∃ x ∈ A, Hits F θ x} := by
  let S := fun n : ℕ => {θ : Dir | ∃ x ∈ A, (1:ℝ) / (n+1) ≤ dist (p:M) (x:M) ∧ Hits F θ x}
  have he : {θ : Dir | ∃ x ∈ A, Hits F θ x} = ⋃ n : ℕ, S n := by
    ext θ
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt h.1
      exact ⟨n,x,hx,hn.le,h⟩
    · rintro ⟨n,x,hx,_,h⟩
      exact ⟨x,hx,h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (closed_hits (F:=F) hA (ε:=1/((n:ℝ)+1)) (by positivity)).measurableSet

variable [MeasurableSpace M] [BorelSpace M]

theorem measurable_exit (hc : (height4.boundaryForm M).lower 1) : Measurable (exitPoint F) := by
  apply measurable_of_isClosed
  intro A hA
  let S := {θ : Dir | ∃ x ∈ A, Hits F θ x}
  let D := {θ : Dir | ∃ x ∈ (univ : Set ((I4).boundary M)), Hits F θ x}
  have hS : MeasurableSet S := measurable_hits hA
  have hD : MeasurableSet D := measurable_hits isClosed_univ
  have hsub : S ⊆ exitPoint F ⁻¹' A := by
    rintro θ ⟨x,hx,he⟩
    rw [mem_preimage,exit_eq hc he]
    exact hx
  have hz (θ : Dir) (h : θ ∉ D) : exitPoint F θ = p := by
    have hn : ¬∃ x, Hits F θ x := by
      rintro ⟨x,hx⟩
      exact h ⟨x,mem_univ _,hx⟩
    rw [exitPoint,dif_neg hn]
  have hm (θ : Dir) (ha : θ ∈ exitPoint F ⁻¹' A) (hd : θ ∈ D) : θ ∈ S := by
    obtain ⟨x,_,hx⟩ := hd
    rw [mem_preimage,exit_eq hc hx] at ha
    exact ⟨x,ha,hx⟩
  by_cases hp : p ∈ A
  · have he : exitPoint F ⁻¹' A = S ∪ Dᶜ := by
      refine Set.Subset.antisymm (fun θ ha => ?_) (union_subset hsub ?_)
      · by_cases h : θ ∈ D
        · exact Or.inl (hm θ ha h)
        · exact Or.inr h
      · intro θ hh
        rwa [mem_preimage,hz θ hh]
    rw [he]
    exact hS.union hD.compl
  · have he : exitPoint F ⁻¹' A = S := by
      refine Set.Subset.antisymm (fun θ ha => hm θ ha ?_) hsub
      by_contra hh
      rw [mem_preimage,hz θ hh] at ha
      exact hp ha
    rwa [he]

end BoundaryArea.Four
