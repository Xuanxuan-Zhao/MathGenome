import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DoubleMinimum
import Mathlib.Basic.ENNReal.Inv

set_option autoImplicit false

namespace Specs.Geo0701.Klingenberg

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData P202.GeodesicData
open Geo0701Specs.InjectivityRadius
open Specs.Geo0701.ConjugateRadius
open Geo0701.Specs.ClosedGeodesics

universe u

/-- Klingenberg's formula with the geometric radii and extended nonnegative lengths. -/
def formulaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
      (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
      injValue g F = min (conjValue S g C hC R hR F hF) (ell g C / 2)

/-- Below the conjugate radius, a nonconstant closed geodesic attains the
infimum of closed geodesic lengths, which equals twice the injectivity radius. -/
def realizedOfLtConjType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
      (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
      injValue g F < conjValue S g C hC R hR F hF →
      ell g C = 2 * injValue g F ∧
        ∃ (P : ℝ) (q : ℝ → Phase S), isClosedGeodesic C P q ∧
          ENNReal.ofReal (closedGeodesicLength g P q) = ell g C

end Specs.Geo0701.Klingenberg
