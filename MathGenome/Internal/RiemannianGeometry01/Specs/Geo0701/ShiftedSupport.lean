import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortenedRegular
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

set_option autoImplicit false

namespace Specs.Geo0701.ShiftedSupport

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.SecondVariationData P202.MinimizingIndexData
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus

universe u

/-- The shifted distance is a smooth upper support at the terminal point of the
chosen unit minimizing geodesic. -/
def shifted_supportType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ {ε t : ℝ}, 0 < ε → ε < t → ∀ (γ : PiecewiseC1Curve S 0 t),
      γ t ≠ γ 0 →
      IsAffineGeodesicSegment C γ 0 t → IsLengthMinimizing g γ →
      (∀ s ∈ Icc (0 : ℝ) t, tangentNorm g (γ s) (segmentTangent S γ 0 t s) = 1) →
      let rε : M → ℝ := fun y => ε + lengthDistance g (γ ε) y
      (∃ U : Set M, IsOpen U ∧ γ t ∈ U ∧ ∀ y ∈ U, SmoothAt (S := S) rε y) ∧
      (∀ y, lengthDistance g (γ 0) y ≤ rε y) ∧
      rε (γ t) = t ∧ lengthDistance g (γ 0) (γ t) = t ∧
      ∀ X : TangentSpace S (γ t),
        differentialValue S rε (γ t) X = pairing g (γ t) (segmentTangent S γ 0 t t) X

end Specs.Geo0701.ShiftedSupport
