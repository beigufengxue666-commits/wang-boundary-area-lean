import BoundaryArea.ParamEnergy

/-! 度量拉回恒等式蕴含联络的坐标变换律，无需给出逆导数。 -/
noncomputable section
set_option maxHeartbeats 1500000
open Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace BoundaryArea.LC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g k : E → Form E} {T : E → E} {x : E}

def Pulls (T : E → E) (g k : E → Form E) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ u v : E, g y u v = k (T y) (partialD u T y) (partialD v T y)

theorem Pulls.injective (hp : Pulls T g k x) (hg : MetricAt g x) :
    Function.Injective (fderiv ℝ T x) := by
  intro u v e
  apply hg.pos.inject
  ext w
  have h₀ : ∀ a b, g x a b = k (T x) (partialD a T x) (partialD b T x) :=
    Filter.Eventually.self_of_nhds hp
  rw [h₀,h₀,partialD,partialD,e]
  rfl

variable [FiniteDimensional ℝ E]

theorem Pulls.connection (hp : Pulls T g k x) (hg : MetricAt g x)
    (hk : MetricAt k (T x)) (ht : ContDiffAt ℝ 2 T x) (u v : E) :
    nabla k T u (partialD v T) x = fderiv ℝ T x (gamma g x u v) := by
  have hi : Function.Injective (fderiv ℝ T x).toLinearMap := hp.injective hg
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let L := fderiv ℝ T x
  have he : ∀ a b, ∃ w, L w = nabla k T a (partialD b T) x := fun a b => hs _
  choose A hA using he
  have ha (a b : E) : A a b = A b a := by
    apply (show Function.Injective L from hi)
    rw [hA,hA,exchange hk ht a b]
  have hd (a b r : E) : fderiv ℝ g x a b r = g x (A a b) r + g x b (A a r) := by
    have heq : (fun y => g y b r) =ᶠ[𝓝 x] pairing k T (partialD b T) (partialD r T) :=
      Filter.Eventually.mono hp fun _ hy => hy b r
    have h₀ := pairing_rule hk (ht.differentiableAt (by norm_num))
      ((partialD_smooth b ht).differentiableAt le_rfl)
      ((partialD_smooth r ht).differentiableAt le_rfl) a
    have hd := hg.smooth.differentiableAt (by norm_num)
    have hb := differentiableAt_const (𝕜:=ℝ) (x:=x) b
    have hr := differentiableAt_const (𝕜:=ℝ) (x:=x) r
    have hdg : partialD a (fun y => g y b r) x = fderiv ℝ g x a b r := by
      rw [partialD_apply a (hd.clm_apply hb) hr,partialD_apply a hd hb]
      simp [partialD]
    have hval : ∀ i j, g x i j = k (T x) (L i) (L j) := Filter.Eventually.self_of_nhds hp
    rw [← hdg,hval,hval,hA,hA]
    exact (congrArg (fun B : E →L[ℝ] ℝ => B a) heq.fderiv_eq).trans h₀
  rw [← hA,unique_symbols hg.pos hg.dg A ha hd]
  rfl

theorem Pulls.push (hp : Pulls T g k x) (hg : MetricAt g x)
    (hk : MetricAt k (T x)) (ht : ContDiffAt ℝ 2 T x)
    {W : E → E} (hw : DifferentiableAt ℝ W x) (u : E) :
    nabla k T u (fun y => fderiv ℝ T y (W y)) x =
      fderiv ℝ T x (nabla g id u W x) := by
  have he := hp.connection hg hk ht u (W x)
  rw [nabla,partialD_twice u _ ht] at he
  have ha := (ht.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have h₀ : partialD u (id : E → E) x = u := by simp [partialD]
  rw [nabla,partialD_apply u ha hw,nabla,h₀,map_add,id_eq,← he]
  change fderiv ℝ (fderiv ℝ T) x u (W x) + _ + _ = _
  unfold partialD
  abel

end BoundaryArea.LC
