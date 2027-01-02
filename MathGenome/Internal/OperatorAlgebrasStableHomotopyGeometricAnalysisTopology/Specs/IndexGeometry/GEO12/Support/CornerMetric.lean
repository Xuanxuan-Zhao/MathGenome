import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners

namespace IndexGeometry.GEO12.ProductCorners
open LiftBundleGeometry

def Spec.invariantMetric : Prop :=
  ∀ {K : CompactGroup} {M : Manifold} {D : SmoothBundle M ℂ}
    {r : BaseAction K M}, Closed M → ∀ L : LinearAction r D,
      ∃ h : D.Metric, MetricInvariant L h

end IndexGeometry.GEO12.ProductCorners
