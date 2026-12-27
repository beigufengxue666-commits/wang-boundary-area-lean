import BoundaryArea.ChartFrame
import BoundaryArea.LocalVariation

/-! 真实边界点与内向单位切向量确定一组局部测地线与角变分数据。 -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 8192
open Manifold Set Filter Topology Bundle Matrix
open scoped Manifold ContDiff
namespace BoundaryArea.LC
open Intrinsic Four Radial

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 3 M] [RiemannianBundle (fun y : M => TangentSpace (𝓡∂ 4) y)]


structure InwardFlow (p : (𝓡∂ 4).boundary M) (w : TangentSpace (𝓡∂ 4) (p:M)) where
  G : Space 4 → Form (Space 4)
  Φ : Flow4
  e : Fin 3 → Space 4
  F : Fin 3 → ℝ → Space 4
  agree : EqOn G (metricIn (𝓡∂ 4) (p:M)) (range (𝓡∂ 4))
  smooth : ContDiffAt ℝ 3 G (extChartAt (𝓡∂ 4) (p:M) (p:M))
  launched : Launched G Φ (extChartAt (𝓡∂ 4) (p:M) (p:M)) (coframe (𝓡∂ 4) (p:M) w) e F
  inward : ∀ᶠ z in 𝓝 ((extChartAt (𝓡∂ 4) (p:M) (p:M),coframe (𝓡∂ 4) (p:M) w),(0:ℝ)),
    0 ≤ height4.h z.1.1 → 0 < z.2 → follows (𝓡∂ 4) (p:M) Φ z

theorem inward_flow [IsContMDiffRiemannianBundle (𝓡∂ 4) 4 (Space 4)
    (fun y : M => TangentSpace (𝓡∂ 4) y)]
    {p : (𝓡∂ 4).boundary M} {w : TangentSpace (𝓡∂ 4) (p:M)} (hu : ‖w‖ = 1)
    (hw : inner ℝ (height4.normal (p:M)) w < 0) : Nonempty (InwardFlow p w) := by
  haveI : IsContMDiffRiemannianBundle (𝓡∂ 4) (↑(3+1:ℕ)) (Space 4)
      (fun y : M => TangentSpace (𝓡∂ 4) y) := by norm_num; infer_instance
  obtain ⟨G,Φ,he,hg,hd,h⟩ := boundary_flow (n:=3) (by decide) p w hw
  obtain ⟨e,ho⟩ := chart_frame hu he
  have hr := h.mono fun _ hz => And.intro hz.1 hz.2.1
  norm_num only [Nat.cast_ofNat] at hr
  obtain ⟨F,hf⟩ := launch_frame hg ho hr
  exact ⟨⟨G,Φ,e,F,he,hd.of_le (by norm_num),hf,h.mono fun _ hz => hz.2.2⟩⟩

namespace InwardFlow
variable {p : (𝓡∂ 4).boundary M} {w : TangentSpace (𝓡∂ 4) (p:M)} (d : InwardFlow p w)

abbrev base (p : (𝓡∂ 4).boundary M) := extChartAt (𝓡∂ 4) (p:M) (p:M)
abbrev vector {p : (𝓡∂ 4).boundary M} (w : TangentSpace (𝓡∂ 4) (p:M)) :=
  coframe (𝓡∂ 4) (p:M) w
def path (t : ℝ) := (extChartAt (𝓡∂ 4) (p:M)).symm (track d.Φ (base p) (vector (p:=p) w) t)
def J := variationJ d.G d.Φ (base p) (vector (p:=p) w) d.e d.F
def V := variationV d.G d.Φ (base p) (vector (p:=p) w) d.e d.F
def K := variationK d.G d.Φ (base p) (vector (p:=p) w) d.F

theorem starts : d.path 0 = (p:M) := by
  unfold path
  rw [d.launched.origin]
  exact (extChartAt (𝓡∂ 4) (p:M)).left_inv (mem_extChartAt_source _)

theorem entered : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    follows (𝓡∂ 4) (p:M) d.Φ ((base p,vector (p:=p) w),t) := by
  have ht : Tendsto (fun t : ℝ => ((base p,vector (p:=p) w),t)) (𝓝 0) (𝓝 ((base p,vector (p:=p) w),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : base p ∈ range (𝓡∂ 4) := mem_range_self _
  rw [height4.model] at he
  filter_upwards [ht.eventually d.inward] with t h
  exact h he

end InwardFlow
end BoundaryArea.LC
