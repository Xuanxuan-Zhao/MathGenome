import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare

namespace Specs.IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.DeRhamCompare

def existence : Prop :=
  ∀ M : Manifold, Closed M → ∀ o : Orientation M, ∃ z, Fundamental o z

end Specs.IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
