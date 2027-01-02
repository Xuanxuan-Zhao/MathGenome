import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners

namespace IndexGeometry.GEO12.ProductEnergy.Spec
open LiftBundleGeometry CompactProduct

def energy : Prop :=
  ∀ (d : BundleData) (c : Corners d), ProductCorners.Compatible c →
    ∀ p : Grid c, p.Energy

end IndexGeometry.GEO12.ProductEnergy.Spec
