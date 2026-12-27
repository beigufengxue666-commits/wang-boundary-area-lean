import Eight.Lipschitz
import Eight.Area

/-! 边界 Poincaré 不等式应用于实际出口微分给出的距离平方。 -/
attribute [local irreducible] Matrix.detRowAlternating
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 65536
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace BoundaryArea.Eight
open LC Intrinsic Rigidity Angle Radial
local notation "I8" => modelWithCornersEuclideanHalfSpace 8
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 8) M] [IsManifold I8 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I8 y)]
    [IsContMDiffRiemannianBundle I8 3 (Space 8) (fun y : M => TangentSpace I8 y)]
    [IsRiemannianManifold I8 M] [CompactSpace M]
local instance creditTwo : IsContMDiffRiemannianBundle I8 2 (Space 8)
    (fun y : M => TangentSpace I8 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)



open ExitCoordinates
variable [MeasurableSpace M] [BorelSpace M]

theorem spectrum_from_poincare (hc : (height8.boundaryForm M).lower 1)
    (h : LipschitzTest M) (p : (I8).boundary M) :
    Collar.Spectral (surface ((I8).boundary M)) (fun x => half (p,x))
      (fun x => measuredCos (p,x)) := by
  let c := referenceDir
  obtain ⟨m,hi,hp⟩ := credit_of_lipschitz hc c h p
  have he : (fun x => Collar.credit m (half (p,x)) (cosine hc c (exitMatrix hc c) (p,x))) =ᵐ[
      surface ((I8).boundary M)] (fun x => Collar.credit m (half (p,x)) (measuredCos (p,x))) := by
    have h₀ : ∀ᵐ x ∂(surface ((I8).boundary M)), x ∈ regularImage hc c p :=
      (naturalCoordinates hc c).full hc c p
    filter_upwards [h₀] with x hx
    obtain ⟨u,hu,rfl⟩ := hx
    rw [(proxy_agrees hc c p hu).1]
  exact ⟨m,hi.congr he,hp.trans_eq (integral_congr_ae he)⟩

theorem spectrum_intrinsic [Nonempty ((I8).boundary M)] (hc : (height8.boundaryForm M).lower 1)
    (h : LipschitzTest M) (p : (I8).boundary M) :
    Collar.Spectral (surface ((I8).boundary M)) (fun x => half (p,x))
      (fun x => Proxy.angle (fun y => infDist y ((I8).boundary M)) ((x:M),(p:M))) := by
  have hp := spectrum_from_poincare hc h p
  unfold measuredCos at hp
  rw [show depthM (M:=M) = fun y => infDist y ((I8).boundary M) from funext depthM_eq_inf] at hp
  exact hp

end BoundaryArea.Eight
end
