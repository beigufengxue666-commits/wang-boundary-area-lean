import BoundaryArea.Shooting
import BoundaryArea.NoExtension
import BoundaryArea.InwardSection
import BoundaryArea.BoundaryJacobi
import BoundaryArea.JointSmooth
import BoundaryArea.NormalColumn
import BoundaryArea.UniqueConnection
import BoundaryArea.ManifoldVelocity
import BoundaryArea.RiemannTensor
import BoundaryArea.CoveredUpper
import BoundaryArea.Inward
import BoundaryArea.ParallelFrame
import BoundaryArea.StandardFour
import BoundaryArea.HeightLevel
import BoundaryArea.PullCurvature
import BoundaryArea.CovariantPath
import BoundaryArea.AngleLower
import BoundaryArea.ModelRays
import BoundaryArea.DistanceSupport
import Lean.Util.CollectAxioms

/-! 只读核对。通过 Lean.collectAxioms 所用的同一遍历，列出内核环境中
四维定理传递使用的 BoundaryArea 声明。检查指定的处于主线内外的引理。 -/
open Lean Elab Command

namespace FourInspection

def report (root : Name) (required standalone : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some _ := env.checked.get.find? root | throwError "unknown root {root}"
  let (_,s) := ((CollectAxioms.collect root).run env).run {}
  for n in required do
    if !s.visited.contains n then throwError "{root} does not use {n}"
  for n in standalone do
    if (env.checked.get.find? n).isNone then throwError "unknown standalone {n}"
    if s.visited.contains n then throwError "{root} now uses {n}"
  let entries := (s.visited.toList.filter fun n => (`BoundaryArea).isPrefixOf n).map Name.toString
  let names := entries.toArray.qsort (· < ·)
  logInfo m!"Root {root}\nAxioms {s.axioms}\nVerified in chain {required}\nChecked separately {standalone}\n{String.intercalate "\n" names.toList}"

run_cmd do
  let separate := [``BoundaryArea.Weak.distance_smoothing, ``BoundaryArea.Four.Defining.angle_lower,
    ``BoundaryArea.Rigidity.Model.regression, ``BoundaryArea.Four.area4]
  let common := [``BoundaryArea.Four.Scan.direct, ``BoundaryArea.MetricVolume.reciprocal,
    ``BoundaryArea.Intrinsic.Slices.full, ``BoundaryArea.Weak.LocalDivergence.stokes,
    ``BoundaryArea.Weak.LocalApprox.smoothing, ``BoundaryArea.Four.Curvature.trace]
  let rigid := [``BoundaryArea.Four.direct_pole, ``BoundaryArea.Four.dense_angle,
    ``BoundaryArea.Four.short_of_extension, ``BoundaryArea.Intrinsic.minimizing]
  let differential := [``BoundaryArea.Four.metric4, ``BoundaryArea.Four.Columns.variation,
    ``BoundaryArea.Four.Columns.equation, ``BoundaryArea.Four.Columns.symmetry,
    ``BoundaryArea.Four.represents_of_column, ``BoundaryArea.LC.operator_sym,
    ``BoundaryArea.LC.metricIn_smooth, ``BoundaryArea.LC.jacobi,
    ``BoundaryArea.LC.nabla_commute, ``BoundaryArea.LC.MetricAt.tensor_skew,
    ``BoundaryArea.Four.Tests.bending, ``BoundaryArea.LC.second_variation,
    ``BoundaryArea.LC.square_second]
  let covering := [``BoundaryArea.Four.finiteCharts, ``BoundaryArea.Four.boundary_cover,
    ``BoundaryArea.Intrinsic.chart_lipschitz, ``BoundaryArea.Four.boundary_patch]
  let localFacts := [``BoundaryArea.Four.shooting4, ``BoundaryArea.Four.global_flow4,
    ``BoundaryArea.Four.wall_short, ``BoundaryArea.LC.InwardFlow.section_data,
    ``BoundaryArea.LC.IVP.Orbit.joint, ``BoundaryArea.LC.parallel_frame, ``BoundaryArea.LC.inward_geodesic,
    ``BoundaryArea.LC.local_geodesic, ``BoundaryArea.LC.Pulls.curvature,
    ``BoundaryArea.LC.covariant_metric, ``BoundaryArea.LC.covariant_torsion,
    ``BoundaryArea.LC.covariant_unique, ``BoundaryArea.LC.covariant_in_chart,
    ``BoundaryArea.LC.riemann_in_chart, ``BoundaryArea.LC.manifold_inward,
    ``BoundaryArea.LC.manifold_interior, ``BoundaryArea.LC.InCharts.velocity,
    ``BoundaryArea.LC.InCharts.speed, ``BoundaryArea.LC.first_variation_on,
    ``BoundaryArea.LC.gauss_radial, ``BoundaryArea.LC.column_of_unit]
  report ``BoundaryArea.Four.covered4
    ([``BoundaryArea.Four.standard4, ``BoundaryArea.Four.Height.boundaryForm] ++
      covering ++ differential ++ common ++ rigid) (localFacts ++ separate)
  report ``BoundaryArea.Four.covered_upper4
    ([``BoundaryArea.Four.upper4, ``BoundaryArea.LC.jacobi, ``BoundaryArea.LC.second_variation] ++
      covering ++ common) (localFacts ++ separate ++ rigid)
  report ``BoundaryArea.Four.standard4
    ([``BoundaryArea.Four.connection4, ``BoundaryArea.Four.height4,
      ``BoundaryArea.Four.Height.raw_inner, ``BoundaryArea.Four.Height.shape_symm,
      ``BoundaryArea.Four.Height.boundaryForm] ++ differential ++ common ++ rigid)
    ([``BoundaryArea.Four.Height.level_derivatives, ``BoundaryArea.LC.local_geodesic,
      ``BoundaryArea.LC.MetricAt.local_unique, ``BoundaryArea.LC.Pulls.curvature,
      ``BoundaryArea.LC.Pulls.geodesic] ++ separate)
  report ``BoundaryArea.Four.connection4 (differential ++ common ++ rigid)
    ([``BoundaryArea.LC.local_geodesic, ``BoundaryArea.LC.MetricAt.local_unique,
      ``BoundaryArea.LC.Pulls.curvature, ``BoundaryArea.LC.Pulls.geodesic] ++ separate)
  report ``BoundaryArea.Four.geometric4_scaled
    (``BoundaryArea.Four.geometric4 :: (common ++ rigid)) separate
  report ``BoundaryArea.Four.upper4 common (separate ++ rigid)
  report ``BoundaryArea.Four.no_extension4
    ([``BoundaryArea.Four.wall_short, ``BoundaryArea.LC.NormalDisk.strict_corner,
      ``BoundaryArea.LC.ExpGerm.gauss, ``BoundaryArea.LC.gauges_near, ``BoundaryArea.LC.chord_bound,
      ``BoundaryArea.LC.IVP.scaled_implicit, ``BoundaryArea.Four.height_bent,
      ``BoundaryArea.Four.Tests.bending, ``BoundaryArea.Four.Columns.variation,
      ``BoundaryArea.Four.direct_pole] ++ covering ++ common)
    ([``BoundaryArea.Four.short_of_extension, ``BoundaryArea.Four.Defining.Extension,
      ``BoundaryArea.Four.shooting4, ``BoundaryArea.Four.global_flow4,
      ``BoundaryArea.LC.InwardFlow.section_data, ``BoundaryArea.Four.boundary_jacobi4] ++ separate)
  report ``BoundaryArea.Four.boundary_jacobi4
    [``BoundaryArea.Four.boundary_columns4, ``BoundaryArea.LC.inward_flow,
      ``BoundaryArea.LC.Launched.variation, ``BoundaryArea.LC.riemann_in_chart,
      ``BoundaryArea.Radial.Frame.jac_rigid, ``BoundaryArea.Radial.Frame.laplace_comparison]
    [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.LC.InwardFlow.section_data
    [``BoundaryArea.LC.ExpGerm.polar, ``BoundaryArea.LC.Launched.polar_metric,
      ``BoundaryArea.LC.Launched.variation] [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.LC.joint_geodesic_flow
    [``BoundaryArea.LC.IVP.Orbit.joint, ``BoundaryArea.LC.IVP.scaled_implicit]
    [``BoundaryArea.Four.no_extension4]

  report ``BoundaryArea.Four.local_polar4
    [``BoundaryArea.Four.pole_axis, ``BoundaryArea.LC.NormalDisk.radius,
      ``BoundaryArea.LC.NormalDisk.Radius.covers, ``BoundaryArea.LC.pull_chart,
      ``BoundaryArea.LC.centered_differential] [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.Four.polar_jacobi4
    [``BoundaryArea.LC.directed_data, ``BoundaryArea.LC.InwardFlow.section_data,
      ``BoundaryArea.Four.columns_flat, ``BoundaryArea.Four.capture_of_radius,
      ``BoundaryArea.LC.NormalDisk.log_segment] [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.Four.global_flow4
    [``BoundaryArea.Four.wall_short, ``BoundaryArea.Four.continuation,
      ``BoundaryArea.Intrinsic.Flow.Single.globalFlow, ``BoundaryArea.Intrinsic.Flow.closed_trajectories,
      ``BoundaryArea.LC.segment_unique, ``BoundaryArea.LC.agree_right,
      ``BoundaryArea.LC.NormalDisk.opposite, ``BoundaryArea.LC.metric_tangent,
      ``BoundaryArea.LC.unit_tangent, ``BoundaryArea.LC.log_linear]
    [``BoundaryArea.Four.no_extension4, ``BoundaryArea.Four.polar_jacobi4]
  report ``BoundaryArea.Four.IsContinuation.chord
    [``BoundaryArea.Intrinsic.unit_segment, ``BoundaryArea.LC.interior_radial,
      ``BoundaryArea.LC.segment_geodesic, ``BoundaryArea.LC.actual_velocity,
      ``BoundaryArea.LC.geodesic_in_charts, ``BoundaryArea.LC.InCharts.velocity]
    [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.Four.exit_onto
    [``BoundaryArea.Four.IsContinuation.chord, ``BoundaryArea.Four.Hits.unique]
    [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.Four.measurable_exit
    [``BoundaryArea.Four.measurable_hits, ``BoundaryArea.Four.closed_hits,
      ``BoundaryArea.Four.Hits.unique] [``BoundaryArea.Four.no_extension4]
  report ``BoundaryArea.Four.shooting4
    [``BoundaryArea.Four.polar_jacobi4, ``BoundaryArea.Four.continuation,
      ``BoundaryArea.Four.IsContinuation.chord, ``BoundaryArea.Four.exit_onto,
      ``BoundaryArea.Four.measurable_exit, ``BoundaryArea.LC.segment_geodesic,
      ``BoundaryArea.Intrinsic.Flow.Single.globalFlow]
    [``BoundaryArea.Four.no_extension4, ``BoundaryArea.Four.Defining.Extension,
      ``BoundaryArea.Four.LocalConstruction, ``BoundaryArea.Four.MetricPaths]

end FourInspection
