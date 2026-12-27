import BoundaryArea.Segments

/-! # 从无穷小的距离比较推出局部距离保持 -/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Set X} {v : Set Y} {F : X → Y}

/-- 极限距离比的上界为 1，不要求存在半径统一的估计。 -/
def FirstOrder (s : Set X) (F : X → Y) : Prop :=
  ∀ x ∈ s, ∀ R : ℝ, 1 < R → ∀ᶠ z in 𝓝[s] x, dist (F z) (F x) ≤ R * dist z x

def LowerOrder (s : Set X) (F : X → Y) : Prop :=
  ∀ x ∈ s, ∀ R : ℝ, 1 < R → ∀ᶠ z in 𝓝[s] x, dist z x ≤ R * dist (F z) (F x)

theorem FirstOrder.le (h : FirstOrder s F) (hcont : ContinuousOn F s)
    {x y : X} {c : ℝ → X} (h₀ : c 0 = x) (h₁ : c 1 = y)
    (hc : ContinuousOn c (Icc 0 1)) (hm : MapsTo c (Icc 0 1) s)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist (c a) (c b) = |a-b| * dist x y) :
    dist (F x) (F y) ≤ dist x y := by
  have htend : Tendsto (fun R : ℝ => R * dist x y) (𝓝[>] 1) (𝓝 (dist x y)) := by
    have hlim : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 (1:ℝ)) := nhdsWithin_le_nhds
    simpa only [one_mul] using hlim.mul_const (dist x y)
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with R hR
  change 1 < R at hR
  let good := {u : ℝ | dist (F (c u)) (F x) ≤ u * (R * dist x y)}
  have hcl : IsClosed (good ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (f := fun t => dist (F (c t)) (F x))
      (fun t ht => ((hcont.comp hc hm) t ht).dist continuousWithinAt_const)
      (continuousOn_id.mul continuousOn_const)
  have hst : 0 ∈ good := by simp [good,h₀]
  have hfit : 1 ∈ good := by
    refine hcl.mem_of_ge_of_forall_exists_gt hst zero_le_one ?_
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self ht.2
    have hright : 𝓝[>] t ≤ 𝓝[Icc (0:ℝ) 1] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT ht.2.2) (fun _ hu => ⟨ht.2.1.trans hu.1.le, hu.2⟩)))
    have htend : Tendsto c (𝓝[>] t) (𝓝[s] (c t)) :=
      ((hc t ht').tendsto_nhdsWithin hm).mono_left hright
    obtain ⟨u,hu,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.2.2)).and
      (htend.eventually (h _ (hm ht') R hR))).exists
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ht'.1.trans hu.1.le, hu.2⟩
    refine ⟨u, ?_, hu⟩
    have hstep := ht.1
    change dist (F (c t)) (F x) ≤ t * (R * dist x y) at hstep
    change dist (F (c u)) (F x) ≤ u * (R * dist x y)
    change dist (F (c u)) (F (c t)) ≤ R * dist (c u) (c t) at he
    rw [hd u hu' t ht', abs_of_pos (sub_pos.mpr hu.1)] at he
    linarith only [hstep, he, dist_triangle (F (c u)) (F (c t)) (F x)]
  change dist (F (c 1)) (F x) ≤ 1 * (R * dist x y) at hfit
  rwa [h₁,dist_comm,one_mul] at hfit


theorem FirstOrder.on_ball (h : FirstOrder s F) (hcont : ContinuousOn F s)
    (hp : Segments s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (F x) (F y) ≤ dist x y := by
  obtain ⟨_,h₀,h₁,hc,hm,hd⟩ := hp _ hx _ hy
  exact h.le hcont h₀ h₁ hc hm hd

/-- 只用局部连续逆，无任何距离比较要求。 -/
structure InverseChart (s : Set X) (F : X → Y) (x : X) where
  G : Y → X
  r : ℝ
  pos : 0 < r
  cont : ContinuousOn G (ball (F x) r)
  maps : MapsTo G (ball (F x) r) s
  right : ∀ y ∈ ball (F x) r, F (G y) = y
  left : ∀ᶠ z in 𝓝[s] x, G (F z) = z

namespace InverseChart
variable {x : X} (c : InverseChart s F x)

theorem first (hl : LowerOrder s F) : FirstOrder (ball (F x) c.r) c.G := by
  intro y hy R hR
  have ht := (c.cont y hy).tendsto_nhdsWithin c.maps
  filter_upwards [ht.eventually (hl _ (c.maps hy) R hR),self_mem_nhdsWithin] with z hz h
  rwa [c.right y hy,c.right z h] at hz

theorem lower (h : LowerOrder s F) (hp : Segments (F '' s)) (hx : x ∈ s)
    {y : Y} (hy : y ∈ ball (F x) c.r) :
    dist (c.G y) x ≤ dist y (F x) := by
  have h₁ : c.G (F x) = x := c.left.self_of_nhdsWithin hx
  have hmem : y ∈ F '' s := ⟨c.G y,c.maps hy,c.right _ hy⟩
  obtain ⟨g,h₀,hend,hc,_,hd⟩ := hp _ (mem_image_of_mem F hx) _ hmem
  have hball : MapsTo g (Icc 0 1) (ball (F x) c.r) := by
    intro t ht
    rw [mem_ball, ← h₀, hd t ht 0 ⟨le_rfl,zero_le_one⟩, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg ht.2)
      (by rw [dist_comm]; exact hy)
  have hh := (c.first h).le c.cont h₀ hend hc hball hd
  rwa [h₁,dist_comm,dist_comm (F x) y] at hh

end InverseChart

end BoundaryArea.Rigidity
