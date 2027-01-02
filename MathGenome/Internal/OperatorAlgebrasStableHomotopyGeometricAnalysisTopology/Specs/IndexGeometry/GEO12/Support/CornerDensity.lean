import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners

namespace IndexGeometry.GEO12.CornerDensity.Spec
open LiftBundleGeometry ProductCorners

def existsInvariant : Prop :=
  ∀ {K : CompactGroup} {M : Manifold}, Closed M → ∀ r : BaseAction K M,
    ∃ (δ : PositiveDensity M) (μ : Sobolev.DensityMeasure δ), DensityInvariant r μ

end IndexGeometry.GEO12.CornerDensity.Spec
