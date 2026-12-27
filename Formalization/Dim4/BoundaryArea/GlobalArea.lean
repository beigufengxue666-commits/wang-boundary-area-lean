import BoundaryArea.ExitControl

/-! 终点只用一张正交换基矩阵。由它和 Jacobi 端点关系同时推出面积分块与散度中的投影关系。 -/
noncomputable section
set_option maxHeartbeats 850000
open Matrix Set
namespace BoundaryArea.Radial
variable {m : ℕ} {b l : ℝ} {C D J : Mat m}

structure EndFrame (b : ℝ) (J D : Mat m) where
  V : Coeff m
  u : Coeff m
  T : Mat m
  orth :
    let R : Ambient m := fromBlocks (fun _ _ => b : Mat 1)
      (fun _ j => V j : Matrix (Fin 1) (Fin m) ℝ)
      (fun i _ => u i : Matrix (Fin m) (Fin 1) ℝ) T
    R * Rᵀ = 1
  endMap : T * D = J

namespace EndFrame
variable (e : EndFrame b J D)

def B : Mat 1 := fun _ _ => b
def W : Matrix (Fin 1) (Fin m) ℝ := fun _ i => e.V i
def U : Matrix (Fin m) (Fin 1) ℝ := fun i _ => e.u i
def R : Ambient m := fromBlocks (B (b:=b)) e.W e.U e.T

theorem rows : B (b:=b) * (B (b:=b))ᵀ + e.W * e.Wᵀ = 1 ∧
    e.U * (B (b:=b))ᵀ + e.T * e.Wᵀ = 0 ∧ e.U * e.Uᵀ + e.T * e.Tᵀ = 1 := by
  have h : e.R * e.Rᵀ = 1 := e.orth
  unfold R at h
  rw [fromBlocks_transpose,fromBlocks_multiply,← fromBlocks_one] at h
  have hh := fromBlocks_inj.mp h
  exact ⟨hh.1,hh.2.2.1,hh.2.2.2⟩

theorem unit : e.V ⬝ᵥ e.V + b^2 = 1 := by
  have h := congrFun (congrFun e.rows.1 0) 0
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,W,Fin.sum_univ_one,
    Matrix.one_apply_eq] at h
  rw [add_comm,pow_two]
  exact h

theorem radial : e.T *ᵥ e.V = (-b) • e.u := by
  funext i
  have h := congrFun (congrFun e.rows.2.1 i) 0
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,W,U,Fin.sum_univ_one,
    Matrix.zero_apply] at h
  rw [Pi.smul_apply,smul_eq_mul,neg_mul,mul_comm b,eq_neg_iff_add_eq_zero,add_comm]
  exact h

theorem ortho : e.T * e.Tᵀ + vecMulVec e.u e.u = 1 := by
  have he : e.U * e.Uᵀ = vecMulVec e.u e.u := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,U,vecMulVec_apply]
  rw [add_comm,← he]
  exact e.rows.2.2

include e in
theorem blocks : ExitBlocks b J D := by
  have h : e.R * e.Rᵀ = 1 := e.orth
  refine ⟨1,e.R,e.W * D,e.Wᵀ,by simp,mul_eq_one_comm.mp h,?_⟩
  have hb : (B (b:=b))ᵀ = B (b:=b) := rfl
  have h₁ := e.rows.1
  have h₂ := e.rows.2.1
  rw [hb] at h₁ h₂
  rw [one_mul,R,fromBlocks_multiply]
  change fromBlocks _ _ _ _ = fromBlocks (B (b:=b) * B (b:=b) + _) _ (e.U * B (b:=b) + _) _
  rw [h₁,h₂,Matrix.mul_zero,zero_add,Matrix.mul_zero,zero_add,e.endMap]

end EndFrame
end BoundaryArea.Radial
end

/-! 在非临界方向上由 D 的逆给出初方向对终点的导数。仅用仿射函数表达一阶数据。 -/
noncomputable section
set_option maxHeartbeats 570000
open Matrix Set
namespace BoundaryArea.Radial.EndFrame
variable {m : ℕ} {b l : ℝ} {D : Mat m}
    (v : Variation m l) (C : Mat m) (e : EndFrame b (v.J l) D)

def tang (i : Fin m) (t : ℝ) : ℝ :=
  e.V i + t * (e.Tᵀ * (v.V l * D⁻¹) - b • C) i i

def normPart (i : Fin m) (t : ℝ) : ℝ :=
  b + t * (((v.V l * D⁻¹)ᵀ *ᵥ e.u + C *ᵥ e.V) i)

def value := ∑ i, deriv (fun t => e.tang v C i t / e.normPart v C i t / 2) 0

def jet (hd : D.det ≠ 0) : DirectionJet v C b (e.value v C) where
  A := e.T
  u := e.u
  V := e.V
  Z := D⁻¹
  unit := e.unit
  radial := e.radial
  ortho := e.ortho
  endDiff := (congrArg (fun M => M * D⁻¹) e.endMap.symm).trans
    (Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd))
  tangent := e.tang v C
  normal := e.normPart v C
  tangZero := by intro i; simp [tang]
  normZero := by intro i; simp [normPart]
  tangDeriv := by
    intro i
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const
      ((e.Tᵀ * (v.V l * D⁻¹) - b • C) i i)).const_add (e.V i))
  normDeriv := by
    intro i
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const
      (((v.V l * D⁻¹)ᵀ *ᵥ e.u + C *ᵥ e.V) i)).const_add b)
  div := rfl

theorem formula (hb : 0 < b) (hd : D.det ≠ 0) :
    e.value v C = (1/2) * ((1/b)*(e.Tᵀ * (v.V l * D⁻¹) - b • C).trace -
      (1/b^2)*(e.V ⬝ᵥ ((v.V l * D⁻¹)ᵀ *ᵥ e.u + C *ᵥ e.V))) :=
  (e.jet v C hd).divergence hb

end BoundaryArea.Radial.EndFrame
end

/-! 由实际出口构造方向、端点、反向余弦与弦上行列式，散度由正则原像确定。 -/
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 8192
open Set Filter Topology Metric Manifold Bundle Matrix
open scoped ContDiff Manifold
namespace BoundaryArea.Four
open LC Intrinsic Rigidity Angle Radial
local notation "I4" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I4 3 M]
    [RiemannianBundle (fun y : M => TangentSpace I4 y)]
    [IsContMDiffRiemannianBundle I4 3 (Space 4) (fun y : M => TangentSpace I4 y)]

    [IsRiemannianManifold I4 M]

local instance assembledPathTwo : IsContMDiffRiemannianBundle I4 2 (Space 4)
    (fun y : M => TangentSpace I4 y) :=
  IsContMDiffRiemannianBundle.of_le (n:=3) (by norm_num)


variable {p : (I4).boundary M} {c : Dir} {f : Polar (Space 4) p} {F : Flow (Space 4) (p:M)}
    {z : Space 4}

variable {A : Polar (Space 4) p} {x : (I4).boundary M} {θ : Dir}

structure FramedChord (A : Polar (Space 4) p) (x : (I4).boundary M) (θ : Dir)
    (D : Mat 3) (b : ℝ) where
  cols : Columns I4 (fun s => A.F (s • (θ:Space 4))) (2*half (p,x))
  tests : Tests I4 (fun s => A.F (s • (θ:Space 4))) (p:M) (x:M) cols.variation
  basis : EndFrame b (cols.J (2*half (p,x))) D
  transverse : Space 4 → Coeff 3
  jacobi : OpenJacobi A θ cols.variation transverse

def FramedChord.assemble {D : Mat 3} {b : ℝ} (w : FramedChord A x θ D b)
    (C : Mat 3) (hd : D.det ≠ 0) : ChordInput A x θ C D b :=
  ⟨w.cols,w.tests,w.basis.blocks,w.basis.value w.cols.variation C,
    w.basis.jet w.cols.variation C hd,w.transverse,w.jacobi⟩

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : Type*} [TopologicalSpace P]
  {hc : (height4.boundaryForm M).lower 1}
  {D : (I4).boundary M → Dir → Mat 3}

structure ChordFamily (P : Type*) [TopologicalSpace P] (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (D : (I4).boundary M → Dir → Mat 3) (p : (I4).boundary M) where
  op : IsOpen (regularDirs D p)
  inj : InjOn (landing hc c D p) (regularDirs D p)
  weight : ContinuousOn (fun u => |(D p u).det|) (regularDirs D p)
  charts : ∀ θ ∈ regularDirs D p,
    Nonempty (MetricVolume.Charts (Space 3) (landing hc c D p) θ |(D p θ).det|)
  slices : Slices P (finiteCharts M) p (landing hc c D p '' regularDirs D p)
  chord : ∀ θ ∈ regularDirs D p, ChordInput (polarAt hc c p) (landing hc c D p θ) θ
    ((height4.boundaryForm M).matrix (landing hc c D p θ)) (D p θ)
      (cosine hc c D (p,landing hc c D p θ))

namespace ChordFamily
variable (d : ChordFamily P hc c D p)

open Classical in
def divergence (x : (I4).boundary M) : ℝ :=
  if h : x ∈ landing hc c D p '' regularDirs D p then
    (d.chord h.choose h.choose_spec.1).d else 0

open Classical in
def jacobian (θ : Dir) : ℝ :=
  if h : θ ∈ regularDirs D p then
    ((d.chord θ h).cols.J (2*half (p,landing hc c D p θ))).det else 0

omit [MeasurableSpace M] [BorelSpace M] in
theorem divergence_eq (θ : Dir) (hu : θ ∈ regularDirs D p) :
    d.divergence (landing hc c D p θ) = (d.chord θ hu).d := by
  have he : landing hc c D p θ ∈ landing hc c D p '' regularDirs D p := ⟨θ,hu,rfl⟩
  rw [divergence,dif_pos he]
  exact congrArg (fun y : regularDirs D p => (d.chord y.1 y.2).d)
    (show (⟨he.choose,he.choose_spec.1⟩ : regularDirs D p) = ⟨θ,hu⟩ from
      Subtype.ext (d.inj he.choose_spec.1 hu he.choose_spec.2))

include d in
omit [MeasurableSpace M] [BorelSpace M] in
theorem regular : MetricVolume.RegularMap (Space 3) (landing hc c D p)
    (fun u => |(D p u).det|) (regularDirs D p) := by
  refine ⟨d.op,?_,fun _ hu => abs_pos.mpr hu,⟨p,?_⟩,d.weight,?_,d.inj,d.charts⟩
  · intro u hu
    exact abs_eq_zero.mpr (not_ne_iff.mp hu)
  · intro u hu
    exact if_neg hu
  · exact (polarAt_full hc c p).hit_continuous hc
      (fun u hu => active_hit (D:=D p) (d.chord u hu).distinct.symm)

def toMetricPaths : MetricPaths P c (finiteCharts M) (height4.boundaryForm M).matrix
    (cosine hc c D) p where
  flow := polarAt hc c p
  X := landing hc c D p
  D := D p
  d := d.divergence
  localMap := d.regular
  slices := d.slices
  inward := fun _ hu => (polarAt_full hc c p).facing (D:=D p) (d.chord _ hu).distinct.symm
  reverse := fun _ hu => reverse_cosine hc c D d.inj hu
  j := d.jacobian
  ray := by
    intro θ hu
    have hm : θ ∈ regularDirs D p := hu
    rw [d.divergence_eq θ hm,jacobian,dif_pos hm]
    exact (d.chord θ hm).complete (polarAt_full hc c p) (wall_short hc)
      (active_hit (D:=D p) (d.chord θ hm).distinct.symm) hu
      (cosine_pos hc c D (d.chord θ hm).distinct)

end ChordFamily

structure RegularInput (P : Type*) [TopologicalSpace P] (hc : (height4.boundaryForm M).lower 1)
    (c : Dir) (D : (I4).boundary M → Dir → Mat 3) (p : (I4).boundary M) where
  op : IsOpen (regularDirs D p)
  inj : InjOn (landing hc c D p) (regularDirs D p)
  weight : ContinuousOn (fun u => |(D p u).det|) (regularDirs D p)
  charts : ∀ θ ∈ regularDirs D p,
    Nonempty (MetricVolume.Charts (Space 3) (landing hc c D p) θ |(D p θ).det|)
  slices : Slices P (finiteCharts M) p (landing hc c D p '' regularDirs D p)
  along : ∀ θ ∈ regularDirs D p, FramedChord (polarAt hc c p) (landing hc c D p θ) θ
    (D p θ)
      (cosine hc c D (p,landing hc c D p θ))

namespace RegularInput
variable (d : RegularInput P hc c D p)

def family : ChordFamily P hc c D p :=
  ⟨d.op,d.inj,d.weight,d.charts,d.slices,fun θ hu =>
    (d.along θ hu).assemble ((height4.boundaryForm M).matrix (landing hc c D p θ)) hu⟩

def toMetricPaths : MetricPaths P c (finiteCharts M) (height4.boundaryForm M).matrix
    (cosine hc c D) p := d.family.toMetricPaths

end RegularInput

theorem area_from_polar4 [Nonempty ((I4).boundary M)] [T2Space P] (hr : RicciSign I4 M)
    (hc : (height4.boundaryForm M).lower 1) (d : ∀ p, RegularInput P hc c D p)
    (a : ∀ p, LocalConstruction (d p).toMetricPaths.paths) :
    let A := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) ((I4).boundary M)).toReal
    let areaSphere := (MeasureTheory.Measure.hausdorffMeasure (3:ℝ) (Metric.sphere (0:Space 4) 1)).toReal
    A ≤ areaSphere ∧ (A = areaSphere ↔ RoundAt ((I4).interior M) (0:Space 4) 1) :=
  no_extension4 hr hc (fun p => (d p).toMetricPaths) a

end BoundaryArea.Four
end
