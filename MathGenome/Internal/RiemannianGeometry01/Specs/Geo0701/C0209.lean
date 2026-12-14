import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.NoInteriorConjugate

set_option autoImplicit false

namespace Geo0701Specs.C0209

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
open P202.CurvatureData P202.SecondVariationData P202.MinimizingIndexData
open P202.NoInteriorConjugateData

universe u

/-- C02.09. Every strictly interior parameter of a length-minimizing affine
geodesic segment is nonconjugate to its initial parameter along the segment. -/
def no_interior_conjugateType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : PiecewiseC1Curve S a b),
      IsAffineGeodesicSegment C γ a b → IsLengthMinimizing g γ →
      ∀ c : ℝ, a < c → c < b → ¬ SegmentConjugate C R γ a c

end Geo0701Specs.C0209
