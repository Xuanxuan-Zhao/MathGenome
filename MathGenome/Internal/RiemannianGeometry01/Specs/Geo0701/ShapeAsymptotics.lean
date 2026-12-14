import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import Mathlib.Analysis.Asymptotics.Defs

set_option autoImplicit false

open scoped Topology
open Filter Set Asymptotics
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.CurvatureData P202.GeodesicData
  P202.CutTimeData P202.JacobiMatrixData

namespace Geo0701Specs.ShapeAsymptotics

universe u

/-- The initial operator-norm expansions and the normalized signed determinant
for the normal Jacobi system in C04.01. Since the geodesic interval is open
and contains zero, positive times sufficiently near zero lie in the interval. -/
def nearZeroType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {F : CurveFamily (Phase S)} {p : M} {v : UnitDirection g p},
    0 ∈ RadialData.timeDomain F p v → ∀ D : RadialData.NormalJacobiSystem C R F p v,
      IsBigO (𝓝[>] (0 : ℝ))
        (fun t => D.A t - t • (1 : Operator (n - 1))) (fun t => t ^ 3) ∧
      IsBigO (𝓝[>] (0 : ℝ))
        (fun t => D.B t - (1 : Operator (n - 1))) (fun t => t ^ 2) ∧
      IsBigO (𝓝[>] (0 : ℝ))
        (fun t => RadialData.shapeOperator D t - t⁻¹ • (1 : Operator (n - 1))) id ∧
      Tendsto (fun t => LinearMap.det (D.A t).toLinearMap / t ^ (n - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 1)

end Geo0701Specs.ShapeAsymptotics
