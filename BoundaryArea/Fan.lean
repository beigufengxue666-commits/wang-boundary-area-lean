import BoundaryArea.BallModel
import BoundaryArea.LocalMetric

/-!
# 由全部最短平直射线得到带边界等距
把指数映射的局部微分性质分离为正则点的逆函数条件及距离比的极限。
-/
noncomputable section
open Set Filter Metric Topology
namespace BoundaryArea.Rigidity.Fan
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace Y]

/-- K 表示指数映射的微分保持内积之处。几何应用要用径向 Gauss 引理
    和黎曼距离的一阶展开给出 estimates，并用逆函数定理给出 inverse。 -/
structure Charts (f : Fan E Y) : Prop where
  estimates : ∀ x ∈ f.D ∩ f.K, f.F x ∈ f.O → ∀ R : ℝ, 1 < R →
    ∀ᶠ z in 𝓝[f.D] x, dist (f.F z) (f.F x) ≤ R * dist z x ∧
      dist z x ≤ R * dist (f.F z) (f.F x)
  inverse : ∀ V : Set E, IsOpen V → V ⊆ f.D → ∀ x ∈ V, x ∈ f.K → f.F x ∈ f.O →
    Nonempty (InverseChart V f.F x)

variable (f : Fan E Y)

theorem round [ProperSpace E] (h : f.CompleteRays) (hc : f.Charts) : Round f.O f.c := by
  have hb : ball f.c 1 ⊆ f.D := fun _ hx => (f.inside h hx).1
  have ho (x : E) (hx : x ∈ ball f.c 1) : f.F x ∈ f.O := f.maps_inside h hx
  have hopen : IsOpen (f.F '' ball f.c 1) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j⟩ := hc.inverse _ isOpen_ball hb x hx (f.inside h hx).2 (ho x hx)
    exact mem_of_superset (ball_mem_nhds _ j.pos) (fun y hy => ⟨j.G y,j.maps hy,j.right y hy⟩)
  have him := f.open_image h hopen
  have hu : FirstOrder (ball f.c 1) f.F := by
    intro x hx R hR
    exact ((hc.estimates x (f.inside h hx) (ho _ hx) R hR).filter_mono
      (nhdsWithin_mono x hb)).mono (fun _ he => he.1)
  have hl : LowerOrder (ball f.c 1) f.F := by
    intro x hx R hR
    exact ((hc.estimates x (f.inside h hx) (ho _ hx) R hR).filter_mono
      (nhdsWithin_mono x hb)).mono (fun _ he => he.2)
  have hpaths : Segments (f.F '' ball f.c 1) := by rw [him]; exact f.paths
  have hden : Dense (f.F '' ball f.c 1) := by rw [him]; exact f.dense
  obtain ⟨hn,hu'⟩ := local_metric (f.cont.mono hb) (convex_ball _ _) hpaths hu hl
    (fun x hx => hc.inverse _ isOpen_ball hb x hx (f.inside h hx).2 (ho x hx))
  have hclosed := closure_minimal hb f.closed
  rw [closure_ball _ one_ne_zero] at hclosed
  obtain ⟨V,hV,hinj⟩ := f.normal
  have hn' : InjOn f.F (ball f.c 1 ∩ V) := by
    intro x hx y hy he
    exact hinj ⟨hb hx.1,hx.2⟩ ⟨hb hy.1,hy.2⟩ he
  have hp : PolarImage (ball f.c 1) f.F f.p :=
    ⟨ball_radial f.unit,fun x hx => f.radial x (hb hx),hn,hu',
      ⟨V,hV,hn'⟩⟩
  exact round_of_polar hp hpaths (f.cont.mono hclosed) hden him

end BoundaryArea.Rigidity.Fan
