import BoundaryArea.Segments

/-!
# 指数映射单射性
交点两条半径相等。反向沿射线作局部提升，三角等号在欧氏空间中唯一，
故两条射线的像一直重合到极点的正规邻域。
-/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace Y]
    {D : Set E} {F : E → Y} {p : Y}

/-- 任一点的邻近像可按距该点相同的距离提升到定义域。 -/
def Lifts (D : Set E) (F : E → Y) : Prop :=
  ∀ x ∈ D, ∀ᶠ q in 𝓝[F '' D] (F x), ∃ z ∈ D, F z = q ∧ dist z x = dist q (F x)

def RadialDomain (D : Set E) := ∀ x ∈ D, ∀ t ∈ Ioc (0:ℝ) 1, t • x ∈ D

theorem ball_radial {c : E} (hc : ‖c‖ = 1) : RadialDomain (ball c 1) := by
  intro x hx t ht
  have h₁ : ‖x-c‖ < 1 := by rwa [← dist_eq_norm]
  rw [mem_ball, dist_eq_norm]
  have he : t • x - c = t • (x-c) - (1-t) • c := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  have h := norm_sub_le (t • (x-c)) ((1-t) • c)
  rw [norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2), hc] at h
  linarith only [h,mul_lt_mul_of_pos_left h₁ ht.1]

theorem unique_straight {x z : E} {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hz : ‖z‖ = u*‖x‖) (hd : dist z (t • x) = (t-u)*‖x‖) : z = u • x := by
  have h : t*‖z-u • x‖^2 = u*‖z-t • x‖^2 + (t-u)*(‖z‖^2-t*u*‖x‖^2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_pos ht]
    ring
  rw [← dist_eq_norm z (t • x), hd, hz] at h
  have hzero : t*‖z-u • x‖^2 = 0 := by rw [h]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hzero).resolve_left ht.ne')))

structure PolarImage (D : Set E) (F : E → Y) (p : Y) : Prop where
  star : RadialDomain D
  radial : ∀ x ∈ D, dist (F x) p = ‖x‖
  near : Near D F
  lift : Lifts D F
  normal : ∃ V ∈ 𝓝 (0:E), InjOn F (D ∩ V)

namespace PolarImage
variable (h : PolarImage D F p) {x y : E}

include h in
theorem back (hx : x ∈ D) (hy : y ∈ D) (he : F x = F y)
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : F (a • x) = F (a • y) := by
  have hn : ‖x‖ = ‖y‖ := by rw [← h.radial x hx, ← h.radial y hy, he]
  have hm {z : E} (hz : z ∈ D) : MapsTo (fun t : ℝ => t • z) (Icc a 1) D :=
    fun _ ht => h.star z hz _ ⟨ha.1.trans_le ht.1, ht.2⟩
  have hc (z : E) : ContinuousOn (fun t : ℝ => t • z) (Icc a 1) := by fun_prop
  let S := {t : ℝ | F (t • x) = F (t • y)}
  have hcl : IsClosed (S ∩ Icc a 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (h.near.cont.comp (hc x) (hm hx))
      (h.near.cont.comp (hc y) (hm hy))
  have htop : 1 ∈ S := by simp [S,he]
  apply hcl.mem_of_ge_of_forall_exists_lt htop ha.2
  intro t ht
  have ht' : t ∈ Icc a 1 := Ioc_subset_Icc_self ht.2
  have hd : 0 < t := ha.1.trans_le ht'.1
  have eq : F (t • x) = F (t • y) := ht.1
  have xt := hm hx ht'
  have yt := hm hy ht'
  have hleft : 𝓝[<] t ≤ 𝓝[Icc a 1] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT ht.2.1) (fun _ hu => ⟨hu.1, hu.2.le.trans ht'.2⟩)))
  have htend : Tendsto (fun u : ℝ => u • x) (𝓝[<] t) (𝓝[D] (t • x)) :=
    (((hc x) t ht').tendsto_nhdsWithin (hm hx)).mono_left hleft
  have hmap : Tendsto F (𝓝[D] (t • x)) (𝓝[F '' D] (F (t • y))) := by
    rw [← eq]
    exact (h.near.cont (t • x) xt).tendsto_nhdsWithin_image
  have hl := (hmap.comp htend).eventually (h.lift _ yt)
  have hf := htend.eventually (h.near _ xt)
  obtain ⟨u,hu,hs,z,hz,hf',hz'⟩ :=
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT ht.2.1)).and (hf.and hl)).exists
  have hu' : 0 ≤ u := ha.1.le.trans hu.1
  have xu := hm hx (show u ∈ Icc a 1 from ⟨hu.1,hu.2.le.trans ht'.2⟩)
  change F z = F (u • x) at hf'
  change dist z (t • y) = dist (F (u • x)) (F (t • y)) at hz'
  have hnorm : ‖z‖ = u*‖y‖ := by
    rw [← h.radial z hz,hf',h.radial _ xu,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu',hn]
  have hdist : dist z (t • y) = (t-u)*‖y‖ := by
    rw [hz',← eq,hs,dist_comm,dist_eq_norm,← sub_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.2),hn]
  rw [unique_straight hd hu' hnorm hdist] at hf'
  exact ⟨u,hf'.symm,hu⟩

include h in
theorem injective : InjOn F D := by
  intro x hx y hy he
  obtain ⟨V,hV,hlocal⟩ := h.normal
  have hsmall (z : E) : ∀ᶠ u : ℝ in 𝓝[>] 0, u • z ∈ V := by
    have hc : Continuous (fun u : ℝ => u • z) := by fun_prop
    have h0 : Tendsto (fun u : ℝ => u • z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact h0 hV
  obtain ⟨u,hu,hux,huy⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))).and
    ((hsmall x).and (hsmall y))).exists
  have hxy := hlocal ⟨h.star _ hx _ hu,hux⟩ ⟨h.star _ hy _ hu,huy⟩ (h.back hx hy he hu)
  exact smul_right_injective E hu.1.ne' hxy

end PolarImage
end BoundaryArea.Rigidity
