import BoundaryArea.GeoSpray

/-! 在紧区间上一致地控制曲线。对未必全局连续的函数，只在复合连续时使用其值。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
namespace IVP
variable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F]

abbrev Time := Set.Icc (0:ℝ) 1
abbrev Arc (G : Type*) [TopologicalSpace G] := C(Time,G)

open Classical in
def pack (v : Time → E) : Arc E := if h : Continuous v then ⟨v,h⟩ else 0

theorem pack_apply {v : Time → E} (h : Continuous v) (s : Time) : pack v s = v s := by
  simp [pack,h]

def applyPath (f : E → F) (u : Arc E) : Arc F := pack (f ∘ u)

theorem path_all {X : Type*} [TopologicalSpace X] {x : X} {p : X → Time → Prop}
    (hp : ∀ s, ∀ᶠ z in 𝓝 (x,s), p z.1 z.2) : ∀ᶠ y in 𝓝 x, ∀ s, p y s := by
  simpa using (isCompact_univ (X:=Time)).eventually_forall_of_forall_eventually
    (x₀:=x) (P:=p) (fun s _ => hp s)

theorem path_near {u : Arc E} {P : E → Prop} (h : ∀ s, ∀ᶠ y in 𝓝 (u s), P y) :
    ∀ᶠ v in 𝓝 u, ∀ s, P (v s) := by
  apply path_all
  intro s
  have he : Continuous (fun z : Arc E × Time => z.1 z.2) := continuous_eval
  exact (he.tendsto (u,s)).eventually (h s)

theorem arc_tendsto {X : Type*} [TopologicalSpace X] {x : X}
    {v : X → Arc E} {u : Arc E}
    (ht : ∀ s : Time, Tendsto (fun z : X × Time => v z.1 z.2) (𝓝 (x,s)) (𝓝 (u s))) :
    Tendsto v (𝓝 x) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ y in 𝓝 x, ∀ s : Time, ‖v y s - u s‖ < ε := by
    apply path_all
    intro s
    have h := ((ht s).sub (u.continuous.tendsto s |>.comp
      (continuous_snd.tendsto (x,s)))).norm
    exact h.eventually (eventually_lt_nhds (show ‖u s - u s‖ < ε by simpa using hε))
  filter_upwards [he] with y hy
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ hε]
  exact hy

theorem path_apply {f : E → F} {u : Arc E} (h : ∀ s, ContinuousAt f (u s)) (s : Time) :
    applyPath f u s = f (u s) :=
  pack_apply (continuous_iff_continuousAt.mpr fun r =>
    (h r).comp (u.continuous.continuousAt)) s

theorem path_continuous {f : E → F} {u : Arc E} (h : ∀ s, ∀ᶠ y in 𝓝 (u s), ContinuousAt f y) :
    ContinuousAt (applyPath f) u := by
  have he : Continuous (fun z : Arc E × Time => z.1 z.2) := continuous_eval
  apply arc_tendsto
  intro s
  rw [path_apply (fun r => (h r).self_of_nhds) s]
  apply ((h s).self_of_nhds.tendsto.comp (he.tendsto (u,s))).congr'
  filter_upwards [(continuous_fst.tendsto (u,s)).eventually (path_near h)] with z hz
  exact (path_apply hz z.2).symm

end IVP
end BoundaryArea.LC
