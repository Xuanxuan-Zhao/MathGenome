import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_2

namespace IndexGeometry.TOP08.Puncture
open Geometry Set

def connectivityStatement : Prop :=
  ∀ n, 3 ≤ n → ∀ M : Space, IsHomotopySphere n M → SimplyConnectedSpace M →
    ∀ D E : Disk n M, Disjoint D.body E.body →
      SimplyConnectedSpace (frontier D.body) → SimplyConnectedSpace (frontier E.body) →
      SimplyConnectedSpace (complement D E)

end IndexGeometry.TOP08.Puncture
