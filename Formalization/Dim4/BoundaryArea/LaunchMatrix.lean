import BoundaryArea.FlowFrame
import BoundaryArea.AngularFields

/-! 从同一个开邻域的流构造平行标架。以该标架投影角向变分和它的协变导数。 -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology
open scoped ContDiff
namespace BoundaryArea.LC
open Radial Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E}
    {m : ℕ} {x v : E} {e : Fin m → E} {F : Fin m → ℝ → E} {Φ : (E × E) × ℝ → E × E}

def track (Φ : (E × E) × ℝ → E × E) (x v : E) (t : ℝ) := (Φ ((x,v),t)).1
def rate (Φ : (E × E) × ℝ → E × E) (x v : E) (t : ℝ) := (Φ ((x,v),t)).2

def variationJ (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (x v : E)
    (e : Fin m → E) (F : Fin m → ℝ → E) (t : ℝ) : Mat m :=
  fun i j => g (track Φ x v t) (partialD varDir (shoot Φ x v (e j)) (0,t)) (F i t)

def variationV (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (x v : E)
    (e : Fin m → E) (F : Fin m → ℝ → E) (t : ℝ) : Mat m :=
  fun i j => g (track Φ x v t)
    (nabla g (shoot Φ x v (e j)) timeDir (partialD varDir (shoot Φ x v (e j))) (0,t)) (F i t)

def variationK (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (x v : E)
    (F : Fin m → ℝ → E) (t : ℝ) : Mat m :=
  sectionMatrix g (track Φ x v t) (rate Φ x v t) (fun i => F i t)

structure Launched (g : E → Form E) (Φ : (E × E) × ℝ → E × E) (x v : E)
    (e : Fin m → E) (F : Fin m → ℝ → E) : Prop where
  metric : MetricAt g x
  ortho : Ortho (g x) (Fin.cons v e)
  regular : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 3 Φ z ∧ Runs g Φ z
  initial : ∀ i, F i 0 = e i
  parallel : ∀ i, Parallel g (track Φ x v) (F i)
  frame : ∀ᶠ t in 𝓝 (0:ℝ), Ortho (g (track Φ x v t)) (Fin.cons (rate Φ x v t) (fun i => F i t))

theorem track_geo (h : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 3 Φ z ∧ Runs g Φ z) :
    ∀ᶠ t in 𝓝 (0:ℝ), GeodesicAt g (track Φ x v) (rate Φ x v) t := by
  have ht : Tendsto (fun t : ℝ => ((x,v),t)) (𝓝 0) (𝓝 ((x,v),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually h).mono fun _ hz => hz.2.2

theorem launch_frame [FiniteDimensional ℝ E] (hg : MetricAt g x)
    (ho : Ortho (g x) (Fin.cons v e))
    (h : ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)), ContDiffAt ℝ 3 Φ z ∧ Runs g Φ z) :
    ∃ F, Launched g Φ x v e F := by
  have hx : track Φ x v 0 = x := congrArg Prod.fst h.self_of_nhds.2.1
  have hv : rate Φ x v 0 = v := congrArg Prod.snd h.self_of_nhds.2.1
  have hh : MetricAt g (track Φ x v 0) := by rw [hx]; exact hg
  have ho' : Ortho (g (track Φ x v 0)) (Fin.cons (rate Φ x v 0) e) := by rw [hx,hv]; exact ho
  obtain ⟨F,hi,hp,hf⟩ := velocity_frame hh (track_geo h) ho'
  exact ⟨F,hg,ho,h,hi,hp,hf⟩

namespace Launched
variable (d : Launched g Φ x v e F)
include d

theorem origin : track Φ x v 0 = x := congrArg Prod.fst d.regular.self_of_nhds.2.1

theorem angular (j : Fin m) :
    Angular g x v (e j) (shoot Φ x v (e j)) (shootV Φ x v (e j)) :=
  shoot_angular d.regular _

theorem zero : variationJ g Φ x v e F 0 = 0 := by
  ext i j
  rw [variationJ,(d.angular j).start_y,map_zero,ContinuousLinearMap.zero_apply]
  rfl

theorem speed : variationV g Φ x v e F 0 = 1 := by
  ext i j
  rw [variationV,(d.angular j).start_dy d.metric,d.origin,d.initial,
    transverse_ortho d.ortho j i,Matrix.one_apply]
  by_cases hij : i = j
  · subst j; rfl
  · rw [if_neg (Ne.symm hij),if_neg hij]

end Launched
end BoundaryArea.LC
