import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.LiftBundleGeometry

def cornerCoefficientType : Prop :=
  ∀ d : BundleData, Nonempty (Coeff d.Z d.E' d.R)

end Specs.IndexGeometry.GEO12
