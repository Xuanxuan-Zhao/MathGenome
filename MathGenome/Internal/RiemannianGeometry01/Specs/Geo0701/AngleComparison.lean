import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelSideEquation
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShiftedSupport
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra

set_option autoImplicit false

namespace Specs.Geo0701.AngleComparison

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open TriangleData
open scoped ENNReal

universe u v

/-- The angle at the common initial point of the two chosen adjacent sides.
The three length equalities match the triangles, including when the other
two vertices coincide. The distance comparison is along the second side. -/
def angle_comparisonType : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [ConnectedSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {Sbar : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (gbar : RiemannianMetric Sbar)
    (k : ℝ), 2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)) (Cbar : Connection (tangentBundle Sbar)),
      IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    (∀ (q : M) (U V : TangentSpace S q) (h : LinearIndependent ℝ ![U, V]),
      k ≤ sectionalCurvature g R q U V h) →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ModelSideEquation.SideEquation k gbar Cbar →
    ∀ {p x y : M} {pbar xbar ybar : N}
      (radial : Side g C x p) (side : Side g C x y)
      (radialBar : Side gbar Cbar xbar pbar) (sideBar : Side gbar Cbar xbar ybar),
      radial.length = radialBar.length →
      side.length = sideBar.length →
      lengthDistance g p y = lengthDistance gbar pbar ybar →
      ENNReal.ofReal ((radial.length + side.length + lengthDistance g p y) / 2) <
        ModelFunctions.bValue k →
      ∀ (ha : 0 < radial.length) (hL : 0 < side.length)
        (haBar : 0 < radialBar.length) (hLBar : 0 < sideBar.length),
        (∀ t ∈ Icc 0 side.length,
          lengthDistance gbar pbar (sideBar.point t) ≤ lengthDistance g p (side.point t)) →
        includedAngle radialBar sideBar haBar hLBar ≤ includedAngle radial side ha hL

end Specs.Geo0701.AngleComparison
