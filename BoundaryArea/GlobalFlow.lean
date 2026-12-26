import BoundaryArea.SingleTrace

/-! 紧致的逐点曲线空间给出全局最短向量域的闭性和端点的连续性。 -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Metric Topology
namespace BoundaryArea.Intrinsic.Flow
variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : M} (f : Flow E p) {r : ℝ} {z : E} {γ η : ℝ → M}

def vectors (r : ℝ) := Prod.fst '' f.trajectories r

theorem mem_vectors : z ∈ f.vectors r ↔ ∃ γ, f.Continues r z γ := by
  constructor
  · rintro ⟨⟨x,a⟩,ha,hx⟩
    change x = z at hx
    subst x
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨(z,a),ha,rfl⟩

open Classical in
def endAt (r : ℝ) (z : E) : M :=
  if h : ∃ γ, f.Continues r z γ then h.choose 1 else p

variable {f}
theorem Continues.endpoint (h : f.Continues r z γ) (hs : f.Single r) :
    f.endAt r z = γ 1 := by
  have he : ∃ a, f.Continues r z a := ⟨γ,h⟩
  rw [endAt,dif_pos he]
  exact hs he.choose_spec h (right_mem_Icc.mpr zero_le_one)

theorem Continues.along (h : f.Continues r z γ) (hs : f.Single r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f.endAt r (t • z) = γ t := by
  simpa only [one_mul] using (h.truncate ht).endpoint hs

variable [CompactSpace M]

theorem closed_vectors (f : Flow E p) (r : ℝ) : IsClosed (f.vectors r) :=
  isClosedMap_fst_of_compactSpace _ (f.closed_trajectories r)

theorem Single.continuous (hs : f.Single r) : ContinuousOn (f.endAt r) (f.vectors r) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro A hA
  let Q := (f.trajectories r) ∩ (fun b : E × (ℝ → M) => b.2 1) ⁻¹' A
  have hQ : IsClosed Q := (f.closed_trajectories r).inter
    (hA.preimage ((continuous_apply (1:ℝ)).comp continuous_snd))
  have he : (f.vectors r).restrict (f.endAt r) ⁻¹' A =
      (Subtype.val : f.vectors r → E) ⁻¹' (Prod.fst '' Q) := by
    ext z
    change f.endAt r z ∈ A ↔ (z:E) ∈ Prod.fst '' Q
    obtain ⟨γ,hγ⟩ := f.mem_vectors.mp z.property
    constructor
    · intro h
      rw [hγ.endpoint hs] at h
      exact ⟨(z,γ),⟨hγ,h⟩,rfl⟩
    · rintro ⟨⟨x,a⟩,⟨ha,hh⟩,hx⟩
      change x = z.val at hx
      subst x
      change f.Continues r z.val a at ha
      rw [ha.endpoint hs]
      exact hh
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hQ).preimage continuous_subtype_val

def Single.globalFlow (hs : f.Single r) (h₀ : (0:E) ∈ f.T) : Flow E p where
  F := f.endAt r
  T := f.vectors r
  closed := f.closed_vectors r
  cont := hs.continuous
  origin := by
    have h : f.Continues r 0 (fun _ => p) := by
      refine ⟨rfl,fun s _ t _ => by simp,?_⟩
      intro t _ _
      rw [smul_zero,f.origin]
      exact ⟨h₀,rfl⟩
    exact h.endpoint hs
  star := by
    intro x hx t ht
    obtain ⟨a,ha⟩ := f.mem_vectors.mp hx
    exact f.mem_vectors.mpr ⟨_,ha.truncate ht⟩
  speed := by
    intro x hx s ha t hb
    obtain ⟨a,h⟩ := f.mem_vectors.mp hx
    rw [h.along hs ha,h.along hs hb,h.isom s ha t hb]

theorem Single.all_shortest (hs : f.Single r) (h₀ : (0:E) ∈ f.T) :
    (hs.globalFlow h₀).D = f.vectors r := by
  refine Set.Subset.antisymm inter_subset_left ?_
  intro x hx
  obtain ⟨a,h⟩ := f.mem_vectors.mp hx
  refine ⟨hx,?_⟩
  change dist (f.endAt r x) p = ‖x‖
  have hu := h.isom 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  rwa [h.start,← h.endpoint hs,sub_zero,abs_one,one_mul] at hu

end BoundaryArea.Intrinsic.Flow
