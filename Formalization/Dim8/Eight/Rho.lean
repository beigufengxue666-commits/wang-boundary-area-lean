import Eight.DensityFormula

/-! 局部体积密度的 C¹ 正则性和带截断函数的散度。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 1100000
open ContinuousLinearMap
namespace BoundaryArea.Neumann
open LC
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g : E → Form E} {X : E → E} {a : E → ℝ}
    (p : Frame (Fin m) E)

theorem product_regular {F : Fin m → E → ℝ}
    (h : ∀ i, ContDiffAt ℝ 1 (F i) x) (s : Finset (Fin m)) :
    ContDiffAt ℝ 1 (fun z => ∏ i ∈ s, F i z) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c:=(1:ℝ)) (x:=x) (𝕜:=ℝ) (n:=1))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem density_regular (hg : ContDiffAt ℝ 1 g x) (hp : 0 < (gram p (g x)).det) :
    ContDiffAt ℝ 1 (volumeDensity p g) x := by
  apply ContDiffAt.sqrt (f:=fun z => (gram p (g z)).det) _ hp.ne'
  simp_rw [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  refine product_regular (F:=fun i z => gram p (g z) (σ i) i) ?_ _
  intro i
  exact (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem tr_cut {V : E → E} (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ V x) :
    p.tr (fderiv ℝ (fun z => a z • V z) x) =
      a x * p.tr (fderiv ℝ V x) + fderiv ℝ a x (V x) := by
  change p.tr (fderiv ℝ (a • V) x) = _
  rw [(ha.hasFDerivAt.smul hv.hasFDerivAt).fderiv,map_add,map_smul,smul_eq_mul,Frame.rank_one]

variable [FiniteDimensional ℝ E]

theorem tr_density (hg : MetricAt g x) (hp : 0 < (gram p (g x)).det)
    (hv : DifferentiableAt ℝ X x) :
    p.tr (fderiv ℝ (fun z => volumeDensity p g z • X z) x) =
      volumeDensity p g x * divAt p (gamma g) X x := by
  let V := fun z => volumeDensity p g z • X z
  have hV : DifferentiableAt ℝ V x :=
    ((density_regular p (hg.smooth.of_le (by norm_num)) hp).differentiableAt le_rfl).smul hv
  rw [← density_div p hg hp hv,Frame.value]
  apply Finset.sum_congr rfl
  intro i _
  let l := fun t : ℝ => x + t • p.e i
  have hl : HasDerivAt l (p.e i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (p.e i)).const_add x
  have hd : HasFDerivAt V (fderiv ℝ V x) (l 0) := by simpa [l] using hV.hasFDerivAt
  have hr := ((p.a i).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hl)).deriv
  simpa only [Function.comp_def,l,V,map_smul,smul_eq_mul] using hr.symm

theorem tr_weighted (hg : MetricAt g x) (hp : 0 < (gram p (g x)).det)
    (hv : DifferentiableAt ℝ X x) (ha : DifferentiableAt ℝ a x) :
    p.tr (fderiv ℝ (fun z => a z • volumeDensity p g z • X z) x) =
      volumeDensity p g x * (a x * divAt p (gamma g) X x + fderiv ℝ a x (X x)) := by
  have hV : DifferentiableAt ℝ (fun z => volumeDensity p g z • X z) x :=
    ((density_regular p (hg.smooth.of_le (by norm_num)) hp).differentiableAt le_rfl).smul hv
  rw [tr_cut p ha hV,tr_density p hg hp hv,map_smul,smul_eq_mul]
  ring

end BoundaryArea.Neumann
end
