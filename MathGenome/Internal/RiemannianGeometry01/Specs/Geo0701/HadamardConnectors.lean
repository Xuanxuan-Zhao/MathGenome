import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0411
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicLines
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Specs.Geo0701.HadamardConnectors

open SmoothManifolds.FrameData SmoothManifolds.TangentData SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.NonpositiveJacobiData P202.CompletenessData
  P202.ExponentialData P202.ConvexNormalData P202.CompleteExponentialData
  P202.FirstVariationData P202.SecondVariationData P202.CurveData
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The position of the geodesic with initial phase given by the endpoint logarithm. -/
def connector (F : CurveFamily (Phase S)) (L : M × M → Phase S)
    (x y : M) (t : ℝ) : M :=
  (F.curve (L (x, y)) t).1

/-- A global smooth logarithm and the affine connectors it determines. -/
structure HasConnectors (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (L : M × M → Phase S) : Prop where
  rightInverse : Function.RightInverse L (endpointMap S F)
  leftInverse : Function.LeftInverse L (endpointMap S F)
  smoothLog : ∀ xy, ManifoldSmoothAt (endpointAtlas S)
    (phaseManifold S).smoothStructure.val L xy
  radial : ∀ x y t, connector F L x y t =
    fiberExponential F (L (x, y)).1 (t • (L (x, y)).2)
  endpoints : ∀ x y, connector F L x y 0 = x ∧ connector F L x y 1 = y
  diagonal : ∀ x t, connector F L x x t = x
  smoothConnector : ∀ z, SegmentSmoothAt S (connector F L) z
  affine : ∀ x y, IsAffineGeodesicSegment C (connector F L x y) 0 1
  minimizing : ∀ x y, ∃ γ : PiecewiseC1Curve S 0 1,
    EqOn γ (connector F L x y) (Icc 0 1) ∧ IsMinimizingGeodesic S g C x y γ
  unique : ∀ x y (γ : ℝ → M), IsAffineGeodesicSegment C γ 0 1 →
    γ 0 = x → γ 1 = y → EqOn γ (connector F L x y) (Icc 0 1)
  energy : ∀ x y, variedEnergy g (fun z => connector F L x y z.2) 0 1 0 =
    lengthDistance g x y ^ 2 / 2
  smoothSquaredDistance : ∀ xy, VectorSmoothAt (endpointAtlas S) (squaredDistance S g) xy
  variation : ∀ (q r : ℝ → Phase S),
    IsGeodesicOn S C univ q → IsGeodesicOn S C univ r → ∀ (s₀ ε : ℝ),
    SmoothVariationOn S
      (fun z => connector F L (q (s₀ + z.1)).1 (r (s₀ + z.1)).1 z.2) ε 0 1

def connectorsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    NonpositiveSectionalCurvature g R → LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∃ L : M × M → Phase S, HasConnectors g C F L

def unitGeodesicIsLineType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    NonpositiveSectionalCurvature g R → LengthMetricComplete g →
    ∀ q : ℝ → Phase S, IsGeodesicOn S C univ q →
    (∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = 1) →
    Specs.Geo0701.GeodesicLines.isUnitLineValue g C hC q

end Specs.Geo0701.HadamardConnectors
